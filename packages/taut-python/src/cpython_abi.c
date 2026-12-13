/* packages/taut-python/src/cpython_abi.c
 *
 * Zero-header, zero-link-dependency dynamic CPython 3.10–3.14 C-API trampoline.
 *
 * Design invariants:
 *   1. Zero `#include <Python.h>` and zero `-lpython` link flags.
 *   2. Zero references to internal `taut_*` runtime symbols (safe under D-19
 *      `-fvisibility=hidden` shared libraries and across both LLVM AOT & Kova).
 *   3. Probes `RTLD_DEFAULT` FIRST so compiled `.taut` extension modules loaded
 *      inside a running Python interpreter bind directly to the host CPython
 *      symbols with zero `dlopen` overhead and work across Python 3.10–3.14.
 *   4. Falls back to `TAUT_PYTHON_LIB` -> standard framework/soname candidates
 *      -> `python3 -c sysconfig` probe when invoked standalone from Taut.
 */

#if !defined(_WIN32)
#  ifndef _GNU_SOURCE
#    define _GNU_SOURCE
#  endif
#endif

#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32)
#  define WIN32_LEAN_AND_MEAN
#  include <windows.h>
#else
#  include <dlfcn.h>
#endif

/* =========================================================================
 * Stable CPython 3.10–3.14 ABI declarations (PEP 384 / PEP 3118)
 * ========================================================================= */

typedef void TautPyObject;
typedef intptr_t TautPySsize;
typedef TautPyObject* (*TautPyCFunction)(TautPyObject* self, TautPyObject* args);

/* Stable 32-byte PyMethodDef (frozen since Python 3.0). */
typedef struct {
    const char* ml_name;
    TautPyCFunction ml_meth;
    int ml_flags;
    const char* ml_doc;
} TautPyMethodDef;

/* Stable 80-byte Py_buffer (PEP 3118 / Stable ABI abi3 since Python 3.11;
 * layout unchanged across CPython 3.8–3.14 on 64-bit platforms). */
typedef struct {
    void* buf;
    TautPyObject* obj;
    TautPySsize len;
    TautPySsize itemsize;
    int readonly;
    int ndim;
    char* format;
    TautPySsize* shape;
    TautPySsize* strides;
    TautPySsize* suboffsets;
    void* internal;
} TautPyBuffer;

typedef void (*fn_Py_InitializeEx)(int);
typedef int (*fn_Py_IsInitialized)(void);
typedef const char* (*fn_Py_GetVersion)(void);
typedef int (*fn_PyGILState_Ensure)(void);
typedef void (*fn_PyGILState_Release)(int);
typedef void (*fn_Py_IncRef)(TautPyObject*);
typedef void (*fn_Py_DecRef)(TautPyObject*);
typedef TautPyObject* (*fn_PyImport_ImportModule)(const char*);
typedef TautPyObject* (*fn_PyImport_AddModule)(const char*);
typedef struct {
    TautPySsize ob_refcnt;
    void* ob_type;
    void* (*m_init)(void);
    TautPySsize m_index;
    TautPyObject* m_copy;
} TautPyModuleDefBase;

typedef struct {
    TautPyModuleDefBase m_base;
    const char* m_name;
    const char* m_doc;
    TautPySsize m_size;
    TautPyMethodDef* m_methods;
    void* m_slots;
    void* m_traverse;
    void* m_clear;
    void* m_free;
} TautPyModuleDef;

typedef TautPyObject* (*fn_PyModule_Create2)(TautPyModuleDef*, int);
typedef TautPyObject* (*fn_PyModule_New)(const char*);
typedef int (*fn_PyModule_AddFunctions)(TautPyObject*, TautPyMethodDef*);
typedef TautPyObject* (*fn_PyModule_GetDict)(TautPyObject*);
typedef TautPyObject* (*fn_PyEval_GetBuiltins)(void);
typedef int (*fn_PyRun_SimpleString)(const char*);
typedef int (*fn_PyRun_SimpleStringFlags)(const char*, void*);
typedef TautPyObject* (*fn_PyRun_String)(const char*, int, TautPyObject*, TautPyObject*);
typedef TautPyObject* (*fn_PyRun_StringFlags)(const char*, int, TautPyObject*, TautPyObject*, void*);
typedef TautPyObject* (*fn_PyObject_GetAttrString)(TautPyObject*, const char*);
typedef int (*fn_PyObject_SetAttrString)(TautPyObject*, const char*, TautPyObject*);
typedef TautPyObject* (*fn_PyObject_GetItem)(TautPyObject*, TautPyObject*);
typedef int (*fn_PyObject_SetItem)(TautPyObject*, TautPyObject*, TautPyObject*);
typedef TautPyObject* (*fn_PyObject_CallObject)(TautPyObject*, TautPyObject*);
typedef TautPyObject* (*fn_PyObject_Vectorcall)(TautPyObject*, TautPyObject* const*, size_t, TautPyObject*);
typedef TautPyObject* (*fn_PyObject_Str)(TautPyObject*);
typedef TautPySsize (*fn_PyObject_Length)(TautPyObject*);
typedef int (*fn_PyObject_IsTrue)(TautPyObject*);
typedef TautPyObject* (*fn_PyLong_FromLongLong)(long long);
typedef long long (*fn_PyLong_AsLongLong)(TautPyObject*);
typedef TautPyObject* (*fn_PyFloat_FromDouble)(double);
typedef double (*fn_PyFloat_AsDouble)(TautPyObject*);
typedef TautPyObject* (*fn_PyBool_FromLong)(long);
typedef TautPyObject* (*fn_PyUnicode_FromStringAndSize)(const char*, TautPySsize);
typedef const char* (*fn_PyUnicode_AsUTF8AndSize)(TautPyObject*, TautPySsize*);
typedef TautPyObject* (*fn_Py_BuildValue)(const char*, ...);
typedef TautPyObject* (*fn_PyTuple_New)(TautPySsize);
typedef int (*fn_PyTuple_SetItem)(TautPyObject*, TautPySsize, TautPyObject*);
typedef TautPyObject* (*fn_PyTuple_GetItem)(TautPyObject*, TautPySsize);
typedef TautPySsize (*fn_PyTuple_Size)(TautPyObject*);
typedef TautPyObject* (*fn_PyList_New)(TautPySsize);
typedef int (*fn_PyList_Append)(TautPyObject*, TautPyObject*);
typedef TautPyObject* (*fn_PyDict_New)(void);
typedef int (*fn_PyDict_SetItemString)(TautPyObject*, const char*, TautPyObject*);
typedef int (*fn_PyObject_CheckBuffer)(TautPyObject*);
typedef int (*fn_PyObject_GetBuffer)(TautPyObject*, TautPyBuffer*, int);
typedef void (*fn_PyBuffer_Release)(TautPyBuffer*);
typedef TautPyObject* (*fn_PyMemoryView_FromMemory)(char*, TautPySsize, int);
typedef TautPyObject* (*fn_PyErr_Occurred)(void);
typedef void (*fn_PyErr_Clear)(void);
typedef void (*fn_PyErr_SetString)(TautPyObject*, const char*);

typedef struct {
    int ready;
    int embedded;
    void* lib;
    fn_Py_InitializeEx Py_InitializeEx;
    fn_Py_IsInitialized Py_IsInitialized;
    fn_Py_GetVersion Py_GetVersion;
    fn_PyGILState_Ensure PyGILState_Ensure;
    fn_PyGILState_Release PyGILState_Release;
    fn_Py_IncRef Py_IncRef;
    fn_Py_DecRef Py_DecRef;
    fn_PyImport_ImportModule PyImport_ImportModule;
    fn_PyImport_AddModule PyImport_AddModule;
    fn_PyModule_Create2 PyModule_Create2;
    fn_PyModule_New PyModule_New;
    fn_PyModule_AddFunctions PyModule_AddFunctions;
    fn_PyModule_GetDict PyModule_GetDict;
    fn_PyEval_GetBuiltins PyEval_GetBuiltins;
    fn_PyRun_SimpleString PyRun_SimpleString;
    fn_PyRun_SimpleStringFlags PyRun_SimpleStringFlags;
    fn_PyRun_String PyRun_String;
    fn_PyRun_StringFlags PyRun_StringFlags;
    fn_PyObject_GetAttrString PyObject_GetAttrString;
    fn_PyObject_SetAttrString PyObject_SetAttrString;
    fn_PyObject_GetItem PyObject_GetItem;
    fn_PyObject_SetItem PyObject_SetItem;
    fn_PyObject_CallObject PyObject_CallObject;
    fn_PyObject_Vectorcall PyObject_Vectorcall;
    fn_PyObject_Str PyObject_Str;
    fn_PyObject_Length PyObject_Length;
    fn_PyObject_IsTrue PyObject_IsTrue;
    fn_PyLong_FromLongLong PyLong_FromLongLong;
    fn_PyLong_AsLongLong PyLong_AsLongLong;
    fn_PyFloat_FromDouble PyFloat_FromDouble;
    fn_PyFloat_AsDouble PyFloat_AsDouble;
    fn_PyBool_FromLong PyBool_FromLong;
    fn_PyUnicode_FromStringAndSize PyUnicode_FromStringAndSize;
    fn_PyUnicode_AsUTF8AndSize PyUnicode_AsUTF8AndSize;
    fn_Py_BuildValue Py_BuildValue;
    fn_PyTuple_New PyTuple_New;
    fn_PyTuple_SetItem PyTuple_SetItem;
    fn_PyTuple_GetItem PyTuple_GetItem;
    fn_PyTuple_Size PyTuple_Size;
    fn_PyList_New PyList_New;
    fn_PyList_Append PyList_Append;
    fn_PyDict_New PyDict_New;
    fn_PyDict_SetItemString PyDict_SetItemString;
    fn_PyObject_CheckBuffer PyObject_CheckBuffer;
    fn_PyObject_GetBuffer PyObject_GetBuffer;
    fn_PyBuffer_Release PyBuffer_Release;
    fn_PyMemoryView_FromMemory PyMemoryView_FromMemory;
    fn_PyErr_Occurred PyErr_Occurred;
    fn_PyErr_Clear PyErr_Clear;
    fn_PyErr_SetString PyErr_SetString;
    TautPyObject** PyExc_ValueError;
    TautPyObject** PyExc_TypeError;
    TautPyObject** PyExc_RuntimeError;
    TautPyObject** PyExc_ImportError;
} TautCPyTable;

static TautCPyTable g_cpy = {0};

static void* tpy_sym(void* handle, const char* name) {
#if defined(_WIN32)
    return (void*)GetProcAddress((HMODULE)handle, name);
#else
    return dlsym(handle, name);
#endif
}

static void* tpy_dlopen_global(const char* path) {
#if defined(_WIN32)
    return (void*)LoadLibraryA(path);
#else
    return dlopen(path, RTLD_LAZY | RTLD_GLOBAL);
#endif
}

static char* tpy_strdup(const char* s) {
    if (!s) return NULL;
    size_t n = strlen(s) + 1;
    char* p = (char*)malloc(n);
    if (p) memcpy(p, s, n);
    return p;
}

/* Returns 1 on success (setting `*out_handle` and `*out_embedded`), 0 if not found.
 * Never uses NULL as a sentinel because Linux glibc defines `RTLD_DEFAULT` as `(void*)0`! */
static int tpy_find_python_handle(void** out_handle, int* out_embedded) {
    *out_handle = NULL;
    *out_embedded = 0;

    /* 1. Embedded fast-path: if running inside CPython, symbols are already live in the host process.
     * Prefer portable POSIX `dlopen(NULL, RTLD_LAZY)` (always non-NULL on Linux & macOS),
     * then fall back to `RTLD_DEFAULT` when available. */
#if defined(_WIN32)
    HMODULE self_mod = GetModuleHandleA(NULL);
    if (self_mod && GetProcAddress(self_mod, "Py_IsInitialized") != NULL) {
        *out_handle = (void*)self_mod;
        *out_embedded = 1;
        return 1;
    }
#else
    void* self_h = dlopen(NULL, RTLD_LAZY);
    if (self_h != NULL && dlsym(self_h, "Py_IsInitialized") != NULL) {
        *out_handle = self_h;
        *out_embedded = 1;
        return 1;
    }
#  ifdef RTLD_DEFAULT
    if (dlsym(RTLD_DEFAULT, "Py_IsInitialized") != NULL) {
        *out_handle = RTLD_DEFAULT;
        *out_embedded = 1;
        return 1;
    }
#  endif
#endif

    /* 2. Explicit TAUT_PYTHON_LIB override. */
    const char* env_lib = getenv("TAUT_PYTHON_LIB");
    if (env_lib && env_lib[0]) {
        void* h = tpy_dlopen_global(env_lib);
        if (h) {
            *out_handle = h;
            return 1;
        }
    }

    /* 3. Ask `python3` for its exact shared library path first so standalone Taut matches active PATH python3. */
#if !defined(_WIN32)
    {
        FILE* fp = popen(
            "python3 -c 'import sysconfig, os, sys; "
            "ld = sysconfig.get_config_var(\"LDLIBRARY\") or \"\"; "
            "inst = sysconfig.get_config_var(\"INSTSONAME\") or \"\"; "
            "ldir = sysconfig.get_config_var(\"LIBDIR\") or \"\"; "
            "fw = sysconfig.get_config_var(\"PYTHONFRAMEWORKPREFIX\") or \"\"; "
            "ma = sysconfig.get_config_var(\"MULTIARCH\") or \"\"; "
            "ver = f\"{sys.version_info.major}.{sys.version_info.minor}\"; "
            "cands = []; "
            "cands += [os.path.join(ldir, inst), os.path.join(ldir, ld), os.path.join(fw, ld)]; "
            "cands += [f\"/usr/lib/{ma}/libpython{ver}.so.1.0\", f\"/usr/lib/{ma}/libpython{ver}.so\"] if ma else []; "
            "cands = [p for p in cands if p and not p.endswith(\".a\") and os.path.isfile(p)]; "
            "print(cands[0] if cands else \"\")' 2>/dev/null",
            "r"
        );
        if (fp) {
            char buf[512];
            buf[0] = '\0';
            if (fgets(buf, sizeof(buf), fp)) {
                size_t n = strlen(buf);
                while (n > 0 && (buf[n - 1] == '\n' || buf[n - 1] == '\r')) {
                    buf[--n] = '\0';
                }
                if (n > 0) {
                    void* h = tpy_dlopen_global(buf);
                    pclose(fp);
                    if (h) {
                        *out_handle = h;
                        return 1;
                    }
                    fp = NULL;
                }
            }
            if (fp) pclose(fp);
        }
    }
#endif

    /* 4. Well-known platform library candidates (CPython 3.10–3.14). */
    static const char* const candidates[] = {
#if defined(__APPLE__)
        "/opt/homebrew/opt/python@3.14/Frameworks/Python.framework/Versions/3.14/Python",
        "/opt/homebrew/opt/python@3.13/Frameworks/Python.framework/Versions/3.13/Python",
        "/opt/homebrew/opt/python@3.12/Frameworks/Python.framework/Versions/3.12/Python",
        "/opt/homebrew/opt/python@3.11/Frameworks/Python.framework/Versions/3.11/Python",
        "/opt/homebrew/opt/python@3.10/Frameworks/Python.framework/Versions/3.10/Python",
        "/Library/Frameworks/Python.framework/Versions/Current/Python",
        "/usr/local/Frameworks/Python.framework/Versions/Current/Python",
        "libpython3.14.dylib",
        "libpython3.13.dylib",
        "libpython3.12.dylib",
        "libpython3.11.dylib",
        "libpython3.10.dylib",
        "libpython3.dylib",
#elif defined(_WIN32)
        "python314.dll",
        "python313.dll",
        "python312.dll",
        "python311.dll",
        "python310.dll",
        "python3.dll",
#else
        "libpython3.14.so.1.0",
        "libpython3.13.so.1.0",
        "libpython3.12.so.1.0",
        "libpython3.11.so.1.0",
        "libpython3.10.so.1.0",
        "libpython3.14.so",
        "libpython3.13.so",
        "libpython3.12.so",
        "libpython3.11.so",
        "libpython3.10.so",
        "libpython3.so",
#endif
        NULL
    };
    for (int i = 0; candidates[i] != NULL; i++) {
        void* h = tpy_dlopen_global(candidates[i]);
        if (h) {
            *out_handle = h;
            return 1;
        }
    }
    return 0;
}

static int tpy_bind_symbols(void* h, int embedded) {
    /* Resolve exception helpers first so any missing-symbol failure raises a real ImportError. */
    g_cpy.PyErr_Occurred = (fn_PyErr_Occurred)tpy_sym(h, "PyErr_Occurred");
    g_cpy.PyErr_Clear = (fn_PyErr_Clear)tpy_sym(h, "PyErr_Clear");
    g_cpy.PyErr_SetString = (fn_PyErr_SetString)tpy_sym(h, "PyErr_SetString");
    g_cpy.PyExc_ValueError = (TautPyObject**)tpy_sym(h, "PyExc_ValueError");
    g_cpy.PyExc_TypeError = (TautPyObject**)tpy_sym(h, "PyExc_TypeError");
    g_cpy.PyExc_RuntimeError = (TautPyObject**)tpy_sym(h, "PyExc_RuntimeError");
    g_cpy.PyExc_ImportError = (TautPyObject**)tpy_sym(h, "PyExc_ImportError");

#define TPY_LOAD(sym) do { \
    g_cpy.sym = (fn_##sym)tpy_sym(h, #sym); \
    if (!g_cpy.sym) { \
        fprintf(stderr, "[taut-python] failed to resolve required CPython symbol: %s\n", #sym); \
        if (g_cpy.PyErr_SetString && g_cpy.PyExc_ImportError && *g_cpy.PyExc_ImportError) { \
            g_cpy.PyErr_SetString(*g_cpy.PyExc_ImportError, "taut-python: missing CPython symbol " #sym); \
        } \
        return 0; \
    } \
} while (0)
#define TPY_LOAD_OPT(sym) do { \
    g_cpy.sym = (fn_##sym)tpy_sym(h, #sym); \
} while (0)

    TPY_LOAD(Py_InitializeEx);
    TPY_LOAD(Py_IsInitialized);
    TPY_LOAD(Py_GetVersion);
    TPY_LOAD(PyGILState_Ensure);
    TPY_LOAD(PyGILState_Release);
    TPY_LOAD(Py_IncRef);
    TPY_LOAD(Py_DecRef);
    TPY_LOAD(PyImport_ImportModule);
    TPY_LOAD(PyImport_AddModule);
    TPY_LOAD(PyModule_Create2);
    TPY_LOAD_OPT(PyModule_New);
    TPY_LOAD_OPT(PyModule_AddFunctions);
    TPY_LOAD(PyModule_GetDict);
    TPY_LOAD_OPT(PyEval_GetBuiltins);
    TPY_LOAD_OPT(PyRun_SimpleString);
    TPY_LOAD_OPT(PyRun_SimpleStringFlags);
    TPY_LOAD_OPT(PyRun_String);
    TPY_LOAD_OPT(PyRun_StringFlags);
    TPY_LOAD(PyObject_GetAttrString);
    TPY_LOAD(PyObject_SetAttrString);
    TPY_LOAD(PyObject_GetItem);
    TPY_LOAD(PyObject_SetItem);
    TPY_LOAD(PyObject_CallObject);
    TPY_LOAD_OPT(PyObject_Vectorcall);
    TPY_LOAD(PyObject_Str);
    TPY_LOAD(PyObject_Length);
    TPY_LOAD(PyObject_IsTrue);
    TPY_LOAD(PyLong_FromLongLong);
    TPY_LOAD(PyLong_AsLongLong);
    TPY_LOAD(PyFloat_FromDouble);
    TPY_LOAD(PyFloat_AsDouble);
    TPY_LOAD(PyBool_FromLong);
    TPY_LOAD(PyUnicode_FromStringAndSize);
    TPY_LOAD(PyUnicode_AsUTF8AndSize);
    TPY_LOAD(Py_BuildValue);
    TPY_LOAD(PyTuple_New);
    TPY_LOAD(PyTuple_SetItem);
    TPY_LOAD(PyTuple_GetItem);
    TPY_LOAD(PyTuple_Size);
    TPY_LOAD(PyList_New);
    TPY_LOAD(PyList_Append);
    TPY_LOAD(PyDict_New);
    TPY_LOAD(PyDict_SetItemString);
    TPY_LOAD(PyObject_CheckBuffer);
    TPY_LOAD(PyObject_GetBuffer);
    TPY_LOAD(PyBuffer_Release);
    TPY_LOAD_OPT(PyMemoryView_FromMemory);
    TPY_LOAD(PyErr_Occurred);
    TPY_LOAD(PyErr_Clear);
    TPY_LOAD(PyErr_SetString);
#undef TPY_LOAD
#undef TPY_LOAD_OPT

    g_cpy.lib = h;
    g_cpy.embedded = embedded;
    g_cpy.ready = 1;
    return 1;
}

/* =========================================================================
 * Exported C-ABI Bridge Functions called by `packages/taut-python/src/`
 * ========================================================================= */

int64_t tpy_init(int64_t init_interpreter) {
    if (!g_cpy.ready) {
        void* h = NULL;
        int embedded = 0;
        if (!tpy_find_python_handle(&h, &embedded)) {
#if !defined(_WIN32)
            const char* err = dlerror();
            fprintf(stderr, "[taut-python] failed to locate CPython runtime handle (dlerror=%s)\n", err ? err : "none");
#else
            fprintf(stderr, "[taut-python] failed to locate CPython runtime handle\n");
#endif
            return 0;
        }
        if (!tpy_bind_symbols(h, embedded)) return 0;
    }
    if (init_interpreter && !g_cpy.Py_IsInitialized()) {
        g_cpy.Py_InitializeEx(0);
    }
    return g_cpy.Py_IsInitialized() ? 1 : 0;
}

int64_t tpy_is_initialized(void) {
    if (!g_cpy.ready) {
        /* Try non-initializing attach so embedded extensions detect live interpreter. */
#if defined(_WIN32)
        HMODULE self_mod = GetModuleHandleA(NULL);
        if (self_mod && GetProcAddress(self_mod, "Py_IsInitialized") != NULL) {
            if (tpy_bind_symbols((void*)self_mod, 1)) {
                return g_cpy.Py_IsInitialized() ? 1 : 0;
            }
        }
#else
        void* self_h = dlopen(NULL, RTLD_LAZY);
        if (self_h != NULL && dlsym(self_h, "Py_IsInitialized") != NULL) {
            if (tpy_bind_symbols(self_h, 1)) {
                return g_cpy.Py_IsInitialized() ? 1 : 0;
            }
        }
#  ifdef RTLD_DEFAULT
        if (dlsym(RTLD_DEFAULT, "Py_IsInitialized") != NULL) {
            if (tpy_bind_symbols(RTLD_DEFAULT, 1)) {
                return g_cpy.Py_IsInitialized() ? 1 : 0;
            }
        }
#  endif
#endif
        return 0;
    }
    return g_cpy.Py_IsInitialized() ? 1 : 0;
}

int64_t tpy_is_embedded(void) {
    return g_cpy.ready ? (int64_t)g_cpy.embedded : 0;
}

const uint8_t* tpy_version_cstr(int64_t* out_len) {
    if (!tpy_init(1)) {
        if (out_len) *out_len = 0;
        return NULL;
    }
    const char* v = g_cpy.Py_GetVersion();
    if (!v) {
        if (out_len) *out_len = 0;
        return NULL;
    }
    if (out_len) *out_len = (int64_t)strlen(v);
    return (const uint8_t*)v;
}

int64_t tpy_gil_ensure(void) {
    if (!tpy_init(1)) return 0;
    return (int64_t)g_cpy.PyGILState_Ensure();
}

void tpy_gil_release(int64_t state) {
    if (g_cpy.ready) {
        g_cpy.PyGILState_Release((int)state);
    }
}

void tpy_incref(void* obj) {
    if (g_cpy.ready && obj) g_cpy.Py_IncRef((TautPyObject*)obj);
}

void tpy_decref(void* obj) {
    if (g_cpy.ready && obj) g_cpy.Py_DecRef((TautPyObject*)obj);
}

int64_t tpy_err_occurred(void) {
    if (!g_cpy.ready) return 0;
    return g_cpy.PyErr_Occurred() != NULL ? 1 : 0;
}

void tpy_err_clear(void) {
    if (g_cpy.ready) g_cpy.PyErr_Clear();
}

void* tpy_err_set_string(int64_t kind, const uint8_t* msg) {
    if (!tpy_init(0)) return NULL;
    TautPyObject* exc = NULL;
    if (kind == 1 && g_cpy.PyExc_ValueError) exc = *g_cpy.PyExc_ValueError;
    else if (kind == 2 && g_cpy.PyExc_TypeError) exc = *g_cpy.PyExc_TypeError;
    else if (g_cpy.PyExc_RuntimeError) exc = *g_cpy.PyExc_RuntimeError;
    if (exc) {
        g_cpy.PyErr_SetString(exc, msg ? (const char*)msg : "taut-python error");
    }
    return NULL;
}

void* tpy_none(void) {
    if (!tpy_init(0)) return NULL;
    return g_cpy.Py_BuildValue("");
}

void* tpy_from_int(int64_t v) {
    if (!tpy_init(0)) return NULL;
    return g_cpy.PyLong_FromLongLong((long long)v);
}

void* tpy_from_float(double v) {
    if (!tpy_init(0)) return NULL;
    return g_cpy.PyFloat_FromDouble(v);
}

void* tpy_from_bool(int64_t b) {
    if (!tpy_init(0)) return NULL;
    return g_cpy.PyBool_FromLong(b ? 1L : 0L);
}

void* tpy_from_utf8(const uint8_t* ptr, int64_t nbytes) {
    if (!tpy_init(0)) return NULL;
    return g_cpy.PyUnicode_FromStringAndSize(ptr ? (const char*)ptr : "", (TautPySsize)nbytes);
}

void* tpy_list_new(void) {
    if (!tpy_init(0)) return NULL;
    return g_cpy.PyList_New(0);
}

int64_t tpy_list_append(void* lst, void* item) {
    if (!g_cpy.ready || !lst || !item) return -1;
    return (int64_t)g_cpy.PyList_Append((TautPyObject*)lst, (TautPyObject*)item);
}

void* tpy_dict_new(void) {
    if (!tpy_init(0)) return NULL;
    return g_cpy.PyDict_New();
}

int64_t tpy_to_int(void* obj, int64_t* out_ok) {
    if (!g_cpy.ready || !obj) {
        if (out_ok) *out_ok = 0;
        return 0;
    }
    long long v = g_cpy.PyLong_AsLongLong((TautPyObject*)obj);
    if (v == -1 && g_cpy.PyErr_Occurred() != NULL) {
        g_cpy.PyErr_Clear();
        if (out_ok) *out_ok = 0;
        return 0;
    }
    if (out_ok) *out_ok = 1;
    return (int64_t)v;
}

double tpy_to_float(void* obj, int64_t* out_ok) {
    if (!g_cpy.ready || !obj) {
        if (out_ok) *out_ok = 0;
        return 0.0;
    }
    double v = g_cpy.PyFloat_AsDouble((TautPyObject*)obj);
    if (v == -1.0 && g_cpy.PyErr_Occurred() != NULL) {
        g_cpy.PyErr_Clear();
        if (out_ok) *out_ok = 0;
        return 0.0;
    }
    if (out_ok) *out_ok = 1;
    return v;
}

int64_t tpy_to_bool(void* obj, int64_t* out_ok) {
    if (!g_cpy.ready || !obj) {
        if (out_ok) *out_ok = 0;
        return 0;
    }
    int r = g_cpy.PyObject_IsTrue((TautPyObject*)obj);
    if (r < 0) {
        g_cpy.PyErr_Clear();
        if (out_ok) *out_ok = 0;
        return 0;
    }
    if (out_ok) *out_ok = 1;
    return (int64_t)r;
}

void* tpy_obj_str(void* obj) {
    if (!g_cpy.ready || !obj) return NULL;
    return g_cpy.PyObject_Str((TautPyObject*)obj);
}

const uint8_t* tpy_unicode_utf8(void* py_str_obj, int64_t* out_len) {
    if (!g_cpy.ready || !py_str_obj) {
        if (out_len) *out_len = 0;
        return NULL;
    }
    TautPySsize sz = 0;
    const char* s = g_cpy.PyUnicode_AsUTF8AndSize((TautPyObject*)py_str_obj, &sz);
    if (!s) {
        g_cpy.PyErr_Clear();
        if (out_len) *out_len = 0;
        return NULL;
    }
    if (out_len) *out_len = (int64_t)sz;
    return (const uint8_t*)s;
}

int64_t tpy_len(void* obj) {
    if (!g_cpy.ready || !obj) return -1;
    TautPySsize n = g_cpy.PyObject_Length((TautPyObject*)obj);
    if (n < 0) {
        g_cpy.PyErr_Clear();
        return -1;
    }
    return (int64_t)n;
}

void* tpy_import_module(const uint8_t* name) {
    if (!tpy_init(1) || !name) return NULL;
    return g_cpy.PyImport_ImportModule((const char*)name);
}

int64_t tpy_exec(const uint8_t* code) {
    if (!tpy_init(1) || !code) return -1;
    if (g_cpy.PyRun_SimpleStringFlags) {
        return (int64_t)g_cpy.PyRun_SimpleStringFlags((const char*)code, NULL);
    }
    if (g_cpy.PyRun_SimpleString) {
        return (int64_t)g_cpy.PyRun_SimpleString((const char*)code);
    }
    return -1;
}

void* tpy_eval(const uint8_t* expr) {
    if (!tpy_init(1) || !expr) return NULL;
    TautPyObject* main_mod = g_cpy.PyImport_AddModule("__main__");
    if (!main_mod) return NULL;
    TautPyObject* globals = g_cpy.PyModule_GetDict(main_mod);
    if (!globals) return NULL;
    /* Py_eval_input == 258 across all CPython 3.x */
    if (g_cpy.PyRun_StringFlags) {
        return g_cpy.PyRun_StringFlags((const char*)expr, 258, globals, globals, NULL);
    }
    if (g_cpy.PyRun_String) {
        return g_cpy.PyRun_String((const char*)expr, 258, globals, globals);
    }
    return NULL;
}

void* tpy_getattr(void* obj, const uint8_t* name) {
    if (!g_cpy.ready || !obj || !name) return NULL;
    return g_cpy.PyObject_GetAttrString((TautPyObject*)obj, (const char*)name);
}

int64_t tpy_setattr(void* obj, const uint8_t* name, void* val) {
    if (!g_cpy.ready || !obj || !name || !val) return -1;
    return (int64_t)g_cpy.PyObject_SetAttrString((TautPyObject*)obj, (const char*)name, (TautPyObject*)val);
}

void* tpy_getitem(void* obj, void* key) {
    if (!g_cpy.ready || !obj || !key) return NULL;
    return g_cpy.PyObject_GetItem((TautPyObject*)obj, (TautPyObject*)key);
}

int64_t tpy_setitem(void* obj, void* key, void* val) {
    if (!g_cpy.ready || !obj || !key || !val) return -1;
    return (int64_t)g_cpy.PyObject_SetItem((TautPyObject*)obj, (TautPyObject*)key, (TautPyObject*)val);
}

void* tpy_call_n(void* callable, const int64_t* raw_args, int64_t nargs) {
    if (!g_cpy.ready || !callable || nargs < 0) return NULL;
    if (g_cpy.PyObject_Vectorcall != NULL && nargs <= 8) {
        TautPyObject* stack_args[8];
        for (int64_t i = 0; i < nargs; i++) {
            stack_args[i] = (TautPyObject*)(uintptr_t)raw_args[i];
        }
        return g_cpy.PyObject_Vectorcall(
            (TautPyObject*)callable,
            nargs > 0 ? stack_args : NULL,
            (size_t)nargs,
            NULL
        );
    }
    TautPyObject* tup = g_cpy.PyTuple_New((TautPySsize)nargs);
    if (!tup) return NULL;
    for (int64_t i = 0; i < nargs; i++) {
        TautPyObject* a = (TautPyObject*)(uintptr_t)raw_args[i];
        g_cpy.Py_IncRef(a);
        g_cpy.PyTuple_SetItem(tup, (TautPySsize)i, a);
    }
    TautPyObject* res = g_cpy.PyObject_CallObject((TautPyObject*)callable, tup);
    g_cpy.Py_DecRef(tup);
    return res;
}

/* =========================================================================
 * Tuple Unpacking for METH_VARARGS Exported Taut Functions
 * ========================================================================= */

int64_t tpy_tuple_size(void* tup) {
    if (!g_cpy.ready || !tup) return -1;
    return (int64_t)g_cpy.PyTuple_Size((TautPyObject*)tup);
}

void* tpy_tuple_get_borrowed(void* tup, int64_t idx) {
    if (!g_cpy.ready || !tup || idx < 0) return NULL;
    return g_cpy.PyTuple_GetItem((TautPyObject*)tup, (TautPySsize)idx);
}

/* =========================================================================
 * Zero-Copy CPython Buffer Protocol (`PyObject_GetBuffer` / `PyBuffer_Release`)
 * ========================================================================= */

int64_t tpy_buf_acquire(
    void* obj,
    int64_t writable,
    int64_t* out_data_addr,
    int64_t* out_byte_len,
    int64_t* out_itemsize,
    int64_t* out_readonly
) {
    if (!tpy_init(0) || !obj) return 0;
    if (!g_cpy.PyObject_CheckBuffer((TautPyObject*)obj)) return 0;
    TautPyBuffer* view = (TautPyBuffer*)calloc(1, sizeof(TautPyBuffer));
    if (!view) return 0;
    /* PyBUF_SIMPLE = 0, PyBUF_WRITABLE = 1 */
    int flags = writable ? 1 : 0;
    if (g_cpy.PyObject_GetBuffer((TautPyObject*)obj, view, flags) != 0) {
        g_cpy.PyErr_Clear();
        free(view);
        return 0;
    }
    if (out_data_addr) *out_data_addr = (int64_t)(uintptr_t)view->buf;
    if (out_byte_len) *out_byte_len = (int64_t)view->len;
    if (out_itemsize) *out_itemsize = (int64_t)(view->itemsize > 0 ? view->itemsize : 1);
    if (out_readonly) *out_readonly = (int64_t)(view->readonly ? 1 : 0);
    return (int64_t)(uintptr_t)view;
}

void tpy_buf_release(int64_t view_handle) {
    if (view_handle == 0) return;
    TautPyBuffer* view = (TautPyBuffer*)(uintptr_t)view_handle;
    if (g_cpy.ready) {
        g_cpy.PyBuffer_Release(view);
    }
    free(view);
}

/* =========================================================================
 * Native CPython Module Builder (`PyModule_Create2`, PEP 384 Stable ABI)
 * ========================================================================= */

typedef struct {
    TautPyMethodDef* defs;
    int64_t len;
    int64_t cap;
} TautPyMethodTable;

int64_t tpy_method_table_new(int64_t cap) {
    if (cap < 4) cap = 4;
    TautPyMethodTable* tbl = (TautPyMethodTable*)calloc(1, sizeof(TautPyMethodTable));
    if (!tbl) return 0;
    tbl->defs = (TautPyMethodDef*)calloc((size_t)(cap + 1), sizeof(TautPyMethodDef));
    if (!tbl->defs) {
        free(tbl);
        return 0;
    }
    tbl->len = 0;
    tbl->cap = cap;
    return (int64_t)(uintptr_t)tbl;
}

int64_t tpy_method_table_add(
    int64_t table_handle,
    const uint8_t* name,
    int64_t fn_addr,
    int64_t flags,
    const uint8_t* doc
) {
    if (table_handle == 0 || !name || fn_addr == 0) return 0;
    TautPyMethodTable* tbl = (TautPyMethodTable*)(uintptr_t)table_handle;
    if (tbl->len >= tbl->cap) {
        int64_t next_cap = tbl->cap * 2;
        TautPyMethodDef* next = (TautPyMethodDef*)calloc((size_t)(next_cap + 1), sizeof(TautPyMethodDef));
        if (!next) return 0;
        memcpy(next, tbl->defs, (size_t)tbl->len * sizeof(TautPyMethodDef));
        free(tbl->defs);
        tbl->defs = next;
        tbl->cap = next_cap;
    }
    TautPyMethodDef* slot = &tbl->defs[tbl->len];
    slot->ml_name = tpy_strdup((const char*)name);
    slot->ml_meth = (TautPyCFunction)(uintptr_t)fn_addr;
    slot->ml_flags = (int)flags;
    slot->ml_doc = doc ? tpy_strdup((const char*)doc) : NULL;
    tbl->len += 1;
    /* Sentinel entry at tbl->defs[tbl->len] remains zero-initialized. */
    return 1;
}

void* tpy_module_create_from_table(
    const uint8_t* mod_name,
    const uint8_t* mod_doc,
    int64_t table_handle
) {
    if (!tpy_init(0) || !mod_name) return NULL;
    TautPyModuleDef* def = (TautPyModuleDef*)calloc(1, sizeof(TautPyModuleDef));
    if (!def) return NULL;
    /* PyModuleDef_HEAD_INIT: ob_refcnt = 1 (PyModuleDef_Init upgrades on 3.12+); ob_type = NULL. */
    def->m_base.ob_refcnt = 1;
    def->m_base.ob_type = NULL;
    def->m_base.m_init = NULL;
    def->m_base.m_index = 0;
    def->m_base.m_copy = NULL;
    def->m_name = tpy_strdup((const char*)mod_name);
    def->m_doc = (mod_doc && mod_doc[0]) ? tpy_strdup((const char*)mod_doc) : NULL;
    def->m_size = -1;
    if (table_handle != 0) {
        TautPyMethodTable* tbl = (TautPyMethodTable*)(uintptr_t)table_handle;
        def->m_methods = tbl->defs;
        /* Keep def and tbl->defs alive for CPython's module & PyCFunction descriptors. */
        free(tbl);
    } else {
        def->m_methods = NULL;
    }
    /* PYTHON_API_VERSION = 1013 (frozen across CPython 3.x). */
    return g_cpy.PyModule_Create2(def, 1013);
}
