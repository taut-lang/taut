//! Zero-Dependency Compact Deterministic Binary `serde` Codec (`Milestone 3`).
//!
//! Designed specifically for `.tautmeta`, `std_meta.bin`, and `fn_<VER>/*.bin` caches:
//! - Unsigned LEB128 varints for `u16`/`u32`/`u64`/lengths/variant indices/field indices
//! - ZigZag + LEB128 for `i16`/`i32`/`i64`
//! - Zero field-name or variant-name strings on disk (`StructSerializer` emits compact
//!   `(field_idx, value)` pairs while correctly honoring `#[serde(skip_serializing_if = ...)]`)
//! - Zero-copy borrowed UTF-8 `&str` / `&[u8]` decoding with strict UTF-8 validation
//! - Strictly fail-closed on truncation, invalid bool/option/char tags, oversized collection
//!   lengths (OOM guard), or trailing unread bytes.

use serde::de::{
    self, Deserialize, DeserializeSeed, EnumAccess, MapAccess, SeqAccess, VariantAccess, Visitor,
};
use serde::ser::{
    self, Serialize, SerializeMap, SerializeSeq, SerializeStruct, SerializeStructVariant,
    SerializeTuple, SerializeTupleStruct, SerializeTupleVariant,
};
use std::fmt;

#[derive(Debug, Clone)]
pub struct BinError(pub String);

impl fmt::Display for BinError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for BinError {}

impl ser::Error for BinError {
    fn custom<T: fmt::Display>(msg: T) -> Self {
        Self(msg.to_string())
    }
}

impl de::Error for BinError {
    fn custom<T: fmt::Display>(msg: T) -> Self {
        Self(msg.to_string())
    }
}

pub type BinResult<T> = Result<T, BinError>;

pub fn to_vec<T: Serialize + ?Sized>(value: &T) -> Result<Vec<u8>, String> {
    let mut ser = BinSerializer {
        buf: Vec::with_capacity(256),
    };
    value.serialize(&mut ser).map_err(|e| e.0)?;
    Ok(ser.buf)
}

pub fn from_slice<'de, T: Deserialize<'de>>(bytes: &'de [u8]) -> Result<T, String> {
    let mut de = BinDeserializer { bytes, pos: 0 };
    let val = T::deserialize(&mut de).map_err(|e| e.0)?;
    if de.pos != bytes.len() {
        return Err(format!(
            "binary decode error: {} trailing byte(s) unread",
            bytes.len() - de.pos
        ));
    }
    Ok(val)
}

// =========================================================================
// Varint / ZigZag Primitives
// =========================================================================

#[inline]
fn write_varint(buf: &mut Vec<u8>, mut v: u64) {
    while v >= 0x80 {
        buf.push(((v as u8) & 0x7F) | 0x80);
        v >>= 7;
    }
    buf.push(v as u8);
}

#[inline]
fn zigzag_encode(v: i64) -> u64 {
    ((v << 1) ^ (v >> 63)) as u64
}

#[inline]
fn zigzag_decode(v: u64) -> i64 {
    ((v >> 1) as i64) ^ (-((v & 1) as i64))
}

// =========================================================================
// Serializer
// =========================================================================

struct BinSerializer {
    buf: Vec<u8>,
}

struct StructSer<'a> {
    ser: &'a mut BinSerializer,
    field_idx: u64,
    emitted: usize,
    expected: usize,
}

impl<'a> SerializeStruct for StructSer<'a> {
    type Ok = ();
    type Error = BinError;

    #[inline]
    fn serialize_field<T: ?Sized + Serialize>(
        &mut self,
        _key: &'static str,
        value: &T,
    ) -> BinResult<()> {
        write_varint(&mut self.ser.buf, self.field_idx);
        self.field_idx += 1;
        self.emitted += 1;
        value.serialize(&mut *self.ser)
    }

    #[inline]
    fn skip_field(&mut self, _key: &'static str) -> BinResult<()> {
        self.field_idx += 1;
        Ok(())
    }

    #[inline]
    fn end(self) -> BinResult<()> {
        if self.emitted != self.expected {
            return Err(BinError(format!(
                "binary encode error: struct field count mismatch (declared={}, emitted={})",
                self.expected, self.emitted
            )));
        }
        Ok(())
    }
}

impl<'a> SerializeStructVariant for StructSer<'a> {
    type Ok = ();
    type Error = BinError;

    #[inline]
    fn serialize_field<T: ?Sized + Serialize>(
        &mut self,
        key: &'static str,
        value: &T,
    ) -> BinResult<()> {
        SerializeStruct::serialize_field(self, key, value)
    }

    #[inline]
    fn skip_field(&mut self, key: &'static str) -> BinResult<()> {
        SerializeStruct::skip_field(self, key)
    }

    #[inline]
    fn end(self) -> BinResult<()> {
        SerializeStruct::end(self)
    }
}

struct SeqSer<'a> {
    ser: &'a mut BinSerializer,
}

impl<'a> SerializeSeq for SeqSer<'a> {
    type Ok = ();
    type Error = BinError;
    #[inline]
    fn serialize_element<T: ?Sized + Serialize>(&mut self, value: &T) -> BinResult<()> {
        value.serialize(&mut *self.ser)
    }
    #[inline]
    fn end(self) -> BinResult<()> {
        Ok(())
    }
}

impl<'a> SerializeTuple for SeqSer<'a> {
    type Ok = ();
    type Error = BinError;
    #[inline]
    fn serialize_element<T: ?Sized + Serialize>(&mut self, value: &T) -> BinResult<()> {
        value.serialize(&mut *self.ser)
    }
    #[inline]
    fn end(self) -> BinResult<()> {
        Ok(())
    }
}

impl<'a> SerializeTupleStruct for SeqSer<'a> {
    type Ok = ();
    type Error = BinError;
    #[inline]
    fn serialize_field<T: ?Sized + Serialize>(&mut self, value: &T) -> BinResult<()> {
        value.serialize(&mut *self.ser)
    }
    #[inline]
    fn end(self) -> BinResult<()> {
        Ok(())
    }
}

impl<'a> SerializeTupleVariant for SeqSer<'a> {
    type Ok = ();
    type Error = BinError;
    #[inline]
    fn serialize_field<T: ?Sized + Serialize>(&mut self, value: &T) -> BinResult<()> {
        value.serialize(&mut *self.ser)
    }
    #[inline]
    fn end(self) -> BinResult<()> {
        Ok(())
    }
}

impl<'a> SerializeMap for SeqSer<'a> {
    type Ok = ();
    type Error = BinError;
    #[inline]
    fn serialize_key<T: ?Sized + Serialize>(&mut self, key: &T) -> BinResult<()> {
        key.serialize(&mut *self.ser)
    }
    #[inline]
    fn serialize_value<T: ?Sized + Serialize>(&mut self, value: &T) -> BinResult<()> {
        value.serialize(&mut *self.ser)
    }
    #[inline]
    fn end(self) -> BinResult<()> {
        Ok(())
    }
}

impl<'a> ser::Serializer for &'a mut BinSerializer {
    type Ok = ();
    type Error = BinError;
    type SerializeSeq = SeqSer<'a>;
    type SerializeTuple = SeqSer<'a>;
    type SerializeTupleStruct = SeqSer<'a>;
    type SerializeTupleVariant = SeqSer<'a>;
    type SerializeMap = SeqSer<'a>;
    type SerializeStruct = StructSer<'a>;
    type SerializeStructVariant = StructSer<'a>;

    fn is_human_readable(&self) -> bool {
        false
    }

    fn serialize_bool(self, v: bool) -> BinResult<()> {
        self.buf.push(if v { 1 } else { 0 });
        Ok(())
    }
    fn serialize_i8(self, v: i8) -> BinResult<()> {
        self.buf.push(v as u8);
        Ok(())
    }
    fn serialize_i16(self, v: i16) -> BinResult<()> {
        write_varint(&mut self.buf, zigzag_encode(v as i64));
        Ok(())
    }
    fn serialize_i32(self, v: i32) -> BinResult<()> {
        write_varint(&mut self.buf, zigzag_encode(v as i64));
        Ok(())
    }
    fn serialize_i64(self, v: i64) -> BinResult<()> {
        write_varint(&mut self.buf, zigzag_encode(v));
        Ok(())
    }
    fn serialize_i128(self, v: i128) -> BinResult<()> {
        self.buf.extend_from_slice(&v.to_le_bytes());
        Ok(())
    }
    fn serialize_u8(self, v: u8) -> BinResult<()> {
        self.buf.push(v);
        Ok(())
    }
    fn serialize_u16(self, v: u16) -> BinResult<()> {
        write_varint(&mut self.buf, v as u64);
        Ok(())
    }
    fn serialize_u32(self, v: u32) -> BinResult<()> {
        write_varint(&mut self.buf, v as u64);
        Ok(())
    }
    fn serialize_u64(self, v: u64) -> BinResult<()> {
        write_varint(&mut self.buf, v);
        Ok(())
    }
    fn serialize_u128(self, v: u128) -> BinResult<()> {
        self.buf.extend_from_slice(&v.to_le_bytes());
        Ok(())
    }
    fn serialize_f32(self, v: f32) -> BinResult<()> {
        self.buf.extend_from_slice(&v.to_le_bytes());
        Ok(())
    }
    fn serialize_f64(self, v: f64) -> BinResult<()> {
        self.buf.extend_from_slice(&v.to_le_bytes());
        Ok(())
    }
    fn serialize_char(self, v: char) -> BinResult<()> {
        write_varint(&mut self.buf, v as u64);
        Ok(())
    }
    fn serialize_str(self, v: &str) -> BinResult<()> {
        write_varint(&mut self.buf, v.len() as u64);
        self.buf.extend_from_slice(v.as_bytes());
        Ok(())
    }
    fn serialize_bytes(self, v: &[u8]) -> BinResult<()> {
        write_varint(&mut self.buf, v.len() as u64);
        self.buf.extend_from_slice(v);
        Ok(())
    }
    fn serialize_none(self) -> BinResult<()> {
        self.buf.push(0);
        Ok(())
    }
    fn serialize_some<T: ?Sized + Serialize>(self, value: &T) -> BinResult<()> {
        self.buf.push(1);
        value.serialize(self)
    }
    fn serialize_unit(self) -> BinResult<()> {
        Ok(())
    }
    fn serialize_unit_struct(self, _name: &'static str) -> BinResult<()> {
        Ok(())
    }
    fn serialize_unit_variant(
        self,
        _name: &'static str,
        variant_index: u32,
        _variant: &'static str,
    ) -> BinResult<()> {
        write_varint(&mut self.buf, variant_index as u64);
        Ok(())
    }
    fn serialize_newtype_struct<T: ?Sized + Serialize>(
        self,
        _name: &'static str,
        value: &T,
    ) -> BinResult<()> {
        value.serialize(self)
    }
    fn serialize_newtype_variant<T: ?Sized + Serialize>(
        self,
        _name: &'static str,
        variant_index: u32,
        _variant: &'static str,
        value: &T,
    ) -> BinResult<()> {
        write_varint(&mut self.buf, variant_index as u64);
        value.serialize(self)
    }
    fn serialize_seq(self, len: Option<usize>) -> BinResult<Self::SerializeSeq> {
        let n = len.ok_or_else(|| BinError("binary encode requires known seq length".into()))?;
        write_varint(&mut self.buf, n as u64);
        Ok(SeqSer { ser: self })
    }
    fn serialize_tuple(self, _len: usize) -> BinResult<Self::SerializeTuple> {
        Ok(SeqSer { ser: self })
    }
    fn serialize_tuple_struct(
        self,
        _name: &'static str,
        _len: usize,
    ) -> BinResult<Self::SerializeTupleStruct> {
        Ok(SeqSer { ser: self })
    }
    fn serialize_tuple_variant(
        self,
        _name: &'static str,
        variant_index: u32,
        _variant: &'static str,
        _len: usize,
    ) -> BinResult<Self::SerializeTupleVariant> {
        write_varint(&mut self.buf, variant_index as u64);
        Ok(SeqSer { ser: self })
    }
    fn serialize_map(self, len: Option<usize>) -> BinResult<Self::SerializeMap> {
        let n = len.ok_or_else(|| BinError("binary encode requires known map length".into()))?;
        write_varint(&mut self.buf, n as u64);
        Ok(SeqSer { ser: self })
    }
    fn serialize_struct(self, _name: &'static str, len: usize) -> BinResult<Self::SerializeStruct> {
        write_varint(&mut self.buf, len as u64);
        Ok(StructSer {
            ser: self,
            field_idx: 0,
            emitted: 0,
            expected: len,
        })
    }
    fn serialize_struct_variant(
        self,
        _name: &'static str,
        variant_index: u32,
        _variant: &'static str,
        len: usize,
    ) -> BinResult<Self::SerializeStructVariant> {
        write_varint(&mut self.buf, variant_index as u64);
        write_varint(&mut self.buf, len as u64);
        Ok(StructSer {
            ser: self,
            field_idx: 0,
            emitted: 0,
            expected: len,
        })
    }
}

// =========================================================================
// Deserializer
// =========================================================================

struct BinDeserializer<'de> {
    bytes: &'de [u8],
    pos: usize,
}

impl<'de> BinDeserializer<'de> {
    #[inline]
    fn remaining(&self) -> usize {
        self.bytes.len().saturating_sub(self.pos)
    }

    #[inline]
    fn read_u8(&mut self) -> BinResult<u8> {
        if self.pos >= self.bytes.len() {
            return Err(BinError("binary decode error: unexpected EOF".into()));
        }
        let b = self.bytes[self.pos];
        self.pos += 1;
        Ok(b)
    }

    #[inline]
    fn read_exact(&mut self, n: usize) -> BinResult<&'de [u8]> {
        let end = self
            .pos
            .checked_add(n)
            .ok_or_else(|| BinError("binary decode error: length overflow".into()))?;
        if end > self.bytes.len() {
            return Err(BinError("binary decode error: unexpected EOF".into()));
        }
        let slice = &self.bytes[self.pos..end];
        self.pos = end;
        Ok(slice)
    }

    #[inline]
    fn read_varint(&mut self) -> BinResult<u64> {
        let mut out = 0u64;
        let mut shift = 0u32;
        loop {
            let b = self.read_u8()?;
            if shift == 63 && b > 1 {
                return Err(BinError("binary decode error: varint u64 overflow".into()));
            }
            out |= ((b & 0x7F) as u64) << shift;
            if (b & 0x80) == 0 {
                return Ok(out);
            }
            shift += 7;
            if shift > 63 {
                return Err(BinError("binary decode error: varint too long".into()));
            }
        }
    }

    #[inline]
    fn read_bounded_len(&mut self) -> BinResult<usize> {
        let raw = self.read_varint()?;
        let len = usize::try_from(raw)
            .map_err(|_| BinError("binary decode error: length exceeds usize".into()))?;
        // Note: zero-sized elements (like `()`) can have len > remaining, so cap conservatively
        // at remaining + 1024 only for non-byte collections, while raw byte slices check exact EOF.
        if len > self.remaining().saturating_add(4096) {
            return Err(BinError("binary decode error: implausible collection length".into()));
        }
        Ok(len)
    }
}

struct SeqDe<'a, 'de> {
    de: &'a mut BinDeserializer<'de>,
    remaining: usize,
}

impl<'a, 'de> SeqAccess<'de> for SeqDe<'a, 'de> {
    type Error = BinError;

    #[inline]
    fn next_element_seed<T: DeserializeSeed<'de>>(&mut self, seed: T) -> BinResult<Option<T::Value>> {
        if self.remaining == 0 {
            return Ok(None);
        }
        self.remaining -= 1;
        seed.deserialize(&mut *self.de).map(Some)
    }

    fn size_hint(&self) -> Option<usize> {
        Some(self.remaining.min(self.de.remaining()))
    }
}

struct MapDe<'a, 'de> {
    de: &'a mut BinDeserializer<'de>,
    remaining: usize,
}

impl<'a, 'de> MapAccess<'de> for MapDe<'a, 'de> {
    type Error = BinError;

    #[inline]
    fn next_key_seed<K: DeserializeSeed<'de>>(&mut self, seed: K) -> BinResult<Option<K::Value>> {
        if self.remaining == 0 {
            return Ok(None);
        }
        self.remaining -= 1;
        seed.deserialize(&mut *self.de).map(Some)
    }

    #[inline]
    fn next_value_seed<V: DeserializeSeed<'de>>(&mut self, seed: V) -> BinResult<V::Value> {
        seed.deserialize(&mut *self.de)
    }

    fn size_hint(&self) -> Option<usize> {
        Some(self.remaining.min(self.de.remaining()))
    }
}

struct StructFieldMapDe<'a, 'de> {
    de: &'a mut BinDeserializer<'de>,
    remaining: usize,
}

impl<'a, 'de> MapAccess<'de> for StructFieldMapDe<'a, 'de> {
    type Error = BinError;

    #[inline]
    fn next_key_seed<K: DeserializeSeed<'de>>(&mut self, seed: K) -> BinResult<Option<K::Value>> {
        if self.remaining == 0 {
            return Ok(None);
        }
        self.remaining -= 1;
        let idx = self.de.read_varint()?;
        seed.deserialize(FieldIndexDe(idx)).map(Some)
    }

    #[inline]
    fn next_value_seed<V: DeserializeSeed<'de>>(&mut self, seed: V) -> BinResult<V::Value> {
        seed.deserialize(&mut *self.de)
    }

    fn size_hint(&self) -> Option<usize> {
        Some(self.remaining.min(self.de.remaining()))
    }
}

struct FieldIndexDe(u64);

impl<'de> de::Deserializer<'de> for FieldIndexDe {
    type Error = BinError;

    fn deserialize_any<V: Visitor<'de>>(self, visitor: V) -> BinResult<V::Value> {
        visitor.visit_u64(self.0)
    }

    fn deserialize_identifier<V: Visitor<'de>>(self, visitor: V) -> BinResult<V::Value> {
        visitor.visit_u64(self.0)
    }

    serde::forward_to_deserialize_any! {
        bool i8 i16 i32 i64 i128 u8 u16 u32 u64 u128 f32 f64 char str string
        bytes byte_buf option unit unit_struct newtype_struct seq tuple
        tuple_struct map struct enum ignored_any
    }
}

struct EnumDe<'a, 'de> {
    de: &'a mut BinDeserializer<'de>,
}

impl<'a, 'de> EnumAccess<'de> for EnumDe<'a, 'de> {
    type Error = BinError;
    type Variant = Self;

    fn variant_seed<V: DeserializeSeed<'de>>(self, seed: V) -> BinResult<(V::Value, Self::Variant)> {
        let idx = self.de.read_varint()?;
        let val = seed.deserialize(FieldIndexDe(idx))?;
        Ok((val, self))
    }
}

impl<'a, 'de> VariantAccess<'de> for EnumDe<'a, 'de> {
    type Error = BinError;

    fn unit_variant(self) -> BinResult<()> {
        Ok(())
    }

    fn newtype_variant_seed<T: DeserializeSeed<'de>>(self, seed: T) -> BinResult<T::Value> {
        seed.deserialize(&mut *self.de)
    }

    fn tuple_variant<V: Visitor<'de>>(self, len: usize, visitor: V) -> BinResult<V::Value> {
        visitor.visit_seq(SeqDe {
            de: self.de,
            remaining: len,
        })
    }

    fn struct_variant<V: Visitor<'de>>(
        self,
        _fields: &'static [&'static str],
        visitor: V,
    ) -> BinResult<V::Value> {
        let len = self.de.read_bounded_len()?;
        visitor.visit_map(StructFieldMapDe {
            de: self.de,
            remaining: len,
        })
    }
}

impl<'a, 'de> de::Deserializer<'de> for &'a mut BinDeserializer<'de> {
    type Error = BinError;

    fn is_human_readable(&self) -> bool {
        false
    }

    fn deserialize_any<V: Visitor<'de>>(self, _visitor: V) -> BinResult<V::Value> {
        Err(BinError("binary codec is schema-directed and does not support deserialize_any".into()))
    }

    fn deserialize_bool<V: Visitor<'de>>(self, visitor: V) -> BinResult<V::Value> {
        match self.read_u8()? {
            0 => visitor.visit_bool(false),
            1 => visitor.visit_bool(true),
            b => Err(BinError(format!("invalid bool tag {}", b))),
        }
    }

    fn deserialize_i8<V: Visitor<'de>>(self, visitor: V) -> BinResult<V::Value> {
        visitor.visit_i8(self.read_u8()? as i8)
    }

    fn deserialize_i16<V: Visitor<'de>>(self, visitor: V) -> BinResult<V::Value> {
        let v = zigzag_decode(self.read_varint()?);
        let i = i16::try_from(v).map_err(|_| BinError("i16 out of range".into()))?;
        visitor.visit_i16(i)
    }

    fn deserialize_i32<V: Visitor<'de>>(self, visitor: V) -> BinResult<V::Value> {
        let v = zigzag_decode(self.read_varint()?);
        let i = i32::try_from(v).map_err(|_| BinError("i32 out of range".into()))?;
        visitor.visit_i32(i)
    }

    fn deserialize_i64<V: Visitor<'de>>(self, visitor: V) -> BinResult<V::Value> {
        visitor.visit_i64(zigzag_decode(self.read_varint()?))
    }

    fn deserialize_i128<V: Visitor<'de>>(self, visitor: V) -> BinResult<V::Value> {
        let s = self.read_exact(16)?;
        visitor.visit_i128(i128::from_le_bytes(s.try_into().unwrap()))
    }

    fn deserialize_u8<V: Visitor<'de>>(self, visitor: V) -> BinResult<V::Value> {
        visitor.visit_u8(self.read_u8()?)
    }

    fn deserialize_u16<V: Visitor<'de>>(self, visitor: V) -> BinResult<V::Value> {
        let v = self.read_varint()?;
        let u = u16::try_from(v).map_err(|_| BinError("u16 out of range".into()))?;
        visitor.visit_u16(u)
    }

    fn deserialize_u32<V: Visitor<'de>>(self, visitor: V) -> BinResult<V::Value> {
        let v = self.read_varint()?;
        let u = u32::try_from(v).map_err(|_| BinError("u32 out of range".into()))?;
        visitor.visit_u32(u)
    }

    fn deserialize_u64<V: Visitor<'de>>(self, visitor: V) -> BinResult<V::Value> {
        visitor.visit_u64(self.read_varint()?)
    }

    fn deserialize_u128<V: Visitor<'de>>(self, visitor: V) -> BinResult<V::Value> {
        let s = self.read_exact(16)?;
        visitor.visit_u128(u128::from_le_bytes(s.try_into().unwrap()))
    }

    fn deserialize_f32<V: Visitor<'de>>(self, visitor: V) -> BinResult<V::Value> {
        let s = self.read_exact(4)?;
        visitor.visit_f32(f32::from_le_bytes(s.try_into().unwrap()))
    }

    fn deserialize_f64<V: Visitor<'de>>(self, visitor: V) -> BinResult<V::Value> {
        let s = self.read_exact(8)?;
        visitor.visit_f64(f64::from_le_bytes(s.try_into().unwrap()))
    }

    fn deserialize_char<V: Visitor<'de>>(self, visitor: V) -> BinResult<V::Value> {
        let v = self.read_varint()?;
        let u = u32::try_from(v).map_err(|_| BinError("char out of range".into()))?;
        let c = char::from_u32(u).ok_or_else(|| BinError("invalid Unicode scalar".into()))?;
        visitor.visit_char(c)
    }

    fn deserialize_str<V: Visitor<'de>>(self, visitor: V) -> BinResult<V::Value> {
        let len = usize::try_from(self.read_varint()?)
            .map_err(|_| BinError("str length overflow".into()))?;
        let slice = self.read_exact(len)?;
        let s = std::str::from_utf8(slice).map_err(|_| BinError("invalid UTF-8 string".into()))?;
        visitor.visit_borrowed_str(s)
    }

    fn deserialize_string<V: Visitor<'de>>(self, visitor: V) -> BinResult<V::Value> {
        self.deserialize_str(visitor)
    }

    fn deserialize_bytes<V: Visitor<'de>>(self, visitor: V) -> BinResult<V::Value> {
        let len = usize::try_from(self.read_varint()?)
            .map_err(|_| BinError("bytes length overflow".into()))?;
        let slice = self.read_exact(len)?;
        visitor.visit_borrowed_bytes(slice)
    }

    fn deserialize_byte_buf<V: Visitor<'de>>(self, visitor: V) -> BinResult<V::Value> {
        self.deserialize_bytes(visitor)
    }

    fn deserialize_option<V: Visitor<'de>>(self, visitor: V) -> BinResult<V::Value> {
        match self.read_u8()? {
            0 => visitor.visit_none(),
            1 => visitor.visit_some(self),
            b => Err(BinError(format!("invalid Option tag {}", b))),
        }
    }

    fn deserialize_unit<V: Visitor<'de>>(self, visitor: V) -> BinResult<V::Value> {
        visitor.visit_unit()
    }

    fn deserialize_unit_struct<V: Visitor<'de>>(
        self,
        _name: &'static str,
        visitor: V,
    ) -> BinResult<V::Value> {
        visitor.visit_unit()
    }

    fn deserialize_newtype_struct<V: Visitor<'de>>(
        self,
        _name: &'static str,
        visitor: V,
    ) -> BinResult<V::Value> {
        visitor.visit_newtype_struct(self)
    }

    fn deserialize_seq<V: Visitor<'de>>(self, visitor: V) -> BinResult<V::Value> {
        let len = self.read_bounded_len()?;
        visitor.visit_seq(SeqDe {
            de: self,
            remaining: len,
        })
    }

    fn deserialize_tuple<V: Visitor<'de>>(self, len: usize, visitor: V) -> BinResult<V::Value> {
        visitor.visit_seq(SeqDe {
            de: self,
            remaining: len,
        })
    }

    fn deserialize_tuple_struct<V: Visitor<'de>>(
        self,
        _name: &'static str,
        len: usize,
        visitor: V,
    ) -> BinResult<V::Value> {
        visitor.visit_seq(SeqDe {
            de: self,
            remaining: len,
        })
    }

    fn deserialize_map<V: Visitor<'de>>(self, visitor: V) -> BinResult<V::Value> {
        let len = self.read_bounded_len()?;
        visitor.visit_map(MapDe {
            de: self,
            remaining: len,
        })
    }

    fn deserialize_struct<V: Visitor<'de>>(
        self,
        _name: &'static str,
        _fields: &'static [&'static str],
        visitor: V,
    ) -> BinResult<V::Value> {
        let len = self.read_bounded_len()?;
        visitor.visit_map(StructFieldMapDe {
            de: self,
            remaining: len,
        })
    }

    fn deserialize_enum<V: Visitor<'de>>(
        self,
        _name: &'static str,
        _variants: &'static [&'static str],
        visitor: V,
    ) -> BinResult<V::Value> {
        visitor.visit_enum(EnumDe { de: self })
    }

    fn deserialize_identifier<V: Visitor<'de>>(self, visitor: V) -> BinResult<V::Value> {
        self.deserialize_str(visitor)
    }

    fn deserialize_ignored_any<V: Visitor<'de>>(self, _visitor: V) -> BinResult<V::Value> {
        Err(BinError("binary codec does not support unknown/ignored struct fields".into()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::checker::ItemCheckDelta;
    use crate::pkg_meta::build_pkg_meta;

    #[test]
    fn bin_codec_roundtrips_pkg_meta_and_item_delta_and_rejects_truncation() {
        let src = r#"
pub record Point {
    pub x Int
    pub y Int
    where x >= 0 && y >= 0
}
pub pure fn dist2(p Point) Int
    requires p.x <= 1000 && p.y <= 1000
    ensures result >= 0
{
    p.x * p.x + p.y * p.y
}
"#;
        let prog = taut_syntax::parse(src).expect("parse");
        let rep = crate::check_program(&prog);
        assert!(rep.ok);
        let meta = build_pkg_meta(&prog, "geom", Some(&rep));
        let bin = to_vec(&meta).expect("encode PackageMetaSummary");
        let json = serde_json::to_vec(&meta).expect("json");
        assert!(
            bin.len() < json.len(),
            "binary encoding ({}B) should be strictly smaller than JSON ({}B)",
            bin.len(),
            json.len()
        );
        let decoded: crate::pkg_meta::PackageMetaSummary =
            from_slice(&bin).expect("decode PackageMetaSummary");
        assert_eq!(decoded, meta);

        // Truncated input must fail closed
        assert!(from_slice::<crate::pkg_meta::PackageMetaSummary>(&bin[..bin.len() - 1]).is_err());
        // Trailing byte must fail closed
        let mut extra = bin.clone();
        extra.push(0x00);
        assert!(from_slice::<crate::pkg_meta::PackageMetaSummary>(&extra).is_err());

        // Also test ItemCheckDelta round-trip (contains NodeId, ProofSet, VerifiedHir, spans, BTreeMaps)
        let mut delta = ItemCheckDelta::default();
        delta.expected_node_count = 42;
        delta.source_file_id = 3;
        delta.proofs = rep.proofs.clone();
        let d_bin = to_vec(&delta).expect("encode ItemCheckDelta");
        let d_dec: ItemCheckDelta = from_slice(&d_bin).expect("decode ItemCheckDelta");
        assert_eq!(d_dec.expected_node_count, 42);
        assert_eq!(d_dec.source_file_id, 3);
        assert_eq!(d_dec.proofs.len(), delta.proofs.len());
    }
}
