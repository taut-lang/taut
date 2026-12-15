use super::*;

fn nat_zero() -> Term {
    Term::c("Nat.zero")
}
fn nat_succ(n: Term) -> Term {
    Term::app(Term::c("Nat.succ"), n)
}

#[test]
fn dep_kernel_proves_nat_add_zero_left_and_right_by_induction_and_eq_sym() {
    let mut env = KernelEnv::new();
    env.add_std_prelude().expect("prelude");

    // Define `nat_add : Nat -> Nat -> Nat` via `Nat.rec.{1}`!
    // `λ m n. Nat.rec (λ _. Nat) n (λ _ ih. Nat.succ ih) m`
    let nat = Term::c("Nat");
    let nat_add_val = Term::lam(
        "m",
        nat.clone(),
        Term::lam(
            "n",
            nat.clone(),
            Term::apps(
                Term::c_levels("Nat.rec", vec![Level::one()]),
                [
                    Term::lam("_", nat.clone(), nat.clone()),
                    Term::bvar(0), // base case: `n`
                    Term::lam(
                        "_",
                        nat.clone(),
                        Term::lam("ih", nat.clone(), nat_succ(Term::bvar(0))),
                    ),
                    Term::bvar(1), // major: `m`
                ],
            ),
        ),
    );
    env.add_def(DefDecl {
        name: "nat_add".into(),
        level_params: vec![],
        ty: Term::arrow(nat.clone(), Term::arrow(nat.clone(), nat.clone())),
        val: nat_add_val,
        is_theorem: false,
    })
    .expect("define nat_add");

    // Verify iota-reduction computes `nat_add 2 1 ≡ 3`!
    let two = nat_succ(nat_succ(nat_zero()));
    let one = nat_succ(nat_zero());
    let three = nat_succ(two.clone());
    assert!(env
        .is_def_eq(
            &LocalCtx::default(),
            &Term::apps(Term::c("nat_add"), [two, one]),
            &three
        )
        .expect("def_eq"));

    // Theorem 1: `∀ n : Nat, Eq Nat (nat_add 0 n) n` — proved purely by `Eq.refl Nat n`!
    let eq0 = Term::c_levels("Eq", vec![Level::zero()]);
    let refl0 = Term::c_levels("Eq.refl", vec![Level::zero()]);
    env.add_def(DefDecl {
        name: "nat_zero_add".into(),
        level_params: vec![],
        ty: Term::pi(
            "n",
            nat.clone(),
            Term::apps(
                eq0.clone(),
                [
                    nat.clone(),
                    Term::apps(Term::c("nat_add"), [nat_zero(), Term::bvar(0)]),
                    Term::bvar(0),
                ],
            ),
        ),
        val: Term::lam("n", nat.clone(), Term::apps(refl0.clone(), [nat.clone(), Term::bvar(0)])),
        is_theorem: true,
    })
    .expect("prove nat_zero_add");

    // Theorem 2: `eq_sym.{u} : Π (A : Type u) (a b : A), Eq A a b -> Eq A b a`
    // Proved via `Eq.rec.{0, u}`!
    let u = Level::param("u");
    let eq_u = Term::c_levels("Eq", vec![u.clone()]);
    let refl_u = Term::c_levels("Eq.refl", vec![u.clone()]);
    let eq_sym_ty = Term::pi(
        "A",
        Term::type_u(u.clone()),
        Term::pi(
            "a",
            Term::bvar(0),
            Term::pi(
                "b",
                Term::bvar(1),
                Term::arrow(
                    Term::apps(eq_u.clone(), [Term::bvar(2), Term::bvar(1), Term::bvar(0)]),
                    Term::apps(eq_u.clone(), [Term::bvar(2), Term::bvar(0), Term::bvar(1)]),
                ),
            ),
        ),
    );
    // Body: `λ A a b h. Eq.rec.{0, u} A a (λ x _. Eq A x a) (Eq.refl A a) b h`
    let eq_sym_val = Term::lam(
        "A",
        Term::type_u(u.clone()),
        Term::lam(
            "a",
            Term::bvar(0),
            Term::lam(
                "b",
                Term::bvar(1),
                Term::lam(
                    "h",
                    Term::apps(eq_u.clone(), [Term::bvar(2), Term::bvar(1), Term::bvar(0)]),
                    Term::apps(
                        Term::c_levels("Eq.rec", vec![Level::zero(), u.clone()]),
                        [
                            Term::bvar(3), // A
                            Term::bvar(2), // a
                            Term::lam(
                                "x",
                                Term::bvar(3),
                                Term::lam(
                                    "_",
                                    Term::apps(eq_u.clone(), [Term::bvar(4), Term::bvar(3), Term::bvar(0)]),
                                    Term::apps(eq_u.clone(), [Term::bvar(5), Term::bvar(1), Term::bvar(4)]),
                                ),
                            ),
                            Term::apps(refl_u.clone(), [Term::bvar(3), Term::bvar(2)]),
                            Term::bvar(1), // b
                            Term::bvar(0), // h
                        ],
                    ),
                ),
            ),
        ),
    );
    env.add_def(DefDecl {
        name: "eq_sym".into(),
        level_params: vec!["u".into()],
        ty: eq_sym_ty,
        val: eq_sym_val,
        is_theorem: true,
    })
    .expect("prove eq_sym");

    // Theorem 3: `∀ n : Nat, Eq Nat (nat_add n 0) n` — proved by structural induction (`Nat.rec.{0}`)!
    // Motive: `λ k : Nat. Eq Nat (nat_add k 0) k`
    // Base: `Eq.refl Nat 0`
    // Step: `λ k (ih : Eq Nat (nat_add k 0) k). Eq.rec.{0, 0} Nat (nat_add k 0) (λ r _. Eq Nat (succ (nat_add k 0)) (succ r)) (Eq.refl Nat (succ (nat_add k 0))) k ih`
    let motive = Term::lam(
        "k",
        nat.clone(),
        Term::apps(
            eq0.clone(),
            [
                nat.clone(),
                Term::apps(Term::c("nat_add"), [Term::bvar(0), nat_zero()]),
                Term::bvar(0),
            ],
        ),
    );
    let step = Term::lam(
        "k",
        nat.clone(),
        Term::lam(
            "ih",
            Term::apps(
                eq0.clone(),
                [
                    nat.clone(),
                    Term::apps(Term::c("nat_add"), [Term::bvar(0), nat_zero()]),
                    Term::bvar(0),
                ],
            ),
            Term::apps(
                Term::c_levels("Eq.rec", vec![Level::zero(), Level::zero()]),
                [
                    nat.clone(),
                    Term::apps(Term::c("nat_add"), [Term::bvar(1), nat_zero()]),
                    Term::lam(
                        "r",
                        nat.clone(),
                        Term::lam(
                            "_",
                            Term::apps(
                                eq0.clone(),
                                [
                                    nat.clone(),
                                    Term::apps(Term::c("nat_add"), [Term::bvar(2), nat_zero()]),
                                    Term::bvar(0),
                                ],
                            ),
                            Term::apps(
                                eq0.clone(),
                                [
                                    nat.clone(),
                                    nat_succ(Term::apps(
                                        Term::c("nat_add"),
                                        [Term::bvar(3), nat_zero()],
                                    )),
                                    nat_succ(Term::bvar(1)),
                                ],
                            ),
                        ),
                    ),
                    Term::apps(
                        refl0.clone(),
                        [
                            nat.clone(),
                            nat_succ(Term::apps(
                                Term::c("nat_add"),
                                [Term::bvar(1), nat_zero()],
                            )),
                        ],
                    ),
                    Term::bvar(1), // k
                    Term::bvar(0), // ih
                ],
            ),
        ),
    );
    env.add_def(DefDecl {
        name: "nat_add_zero".into(),
        level_params: vec![],
        ty: Term::pi(
            "n",
            nat.clone(),
            Term::apps(
                eq0.clone(),
                [
                    nat.clone(),
                    Term::apps(Term::c("nat_add"), [Term::bvar(0), nat_zero()]),
                    Term::bvar(0),
                ],
            ),
        ),
        val: Term::lam(
            "n",
            nat.clone(),
            Term::apps(
                Term::c_levels("Nat.rec", vec![Level::zero()]),
                [
                    motive,
                    Term::apps(refl0, [nat.clone(), nat_zero()]),
                    step,
                    Term::bvar(0),
                ],
            ),
        ),
        is_theorem: true,
    })
    .expect("prove nat_add_zero by induction");

    // Proof irrelevance check: two distinct proofs of `True` are definitionally equal!
    env.add_def(DefDecl {
        name: "p1".into(),
        level_params: vec![],
        ty: Term::c("True"),
        val: Term::c("True.intro"),
        is_theorem: true,
    })
    .unwrap();
    env.add_def(DefDecl {
        name: "p2".into(),
        level_params: vec![],
        ty: Term::c("True"),
        val: Term::c("True.intro"),
        is_theorem: true,
    })
    .unwrap();
    assert!(env
        .is_def_eq(&LocalCtx::default(), &Term::c("p1"), &Term::c("p2"))
        .unwrap());

    // Export & independently replay zero-Z3 certificate bundle!
    let tmp = std::env::temp_dir().join(format!("taut_dep_kernel_test_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    let n = export_dep_kernel_bundle(&tmp, &env).expect("export");
    assert!(n >= 8);
    let rep = verify_dep_kernel_bundle_dir(&tmp).expect("verify bundle");
    assert!(rep.ok, "zero-Z3 kernel replay failed: {:?}", rep.failed);
    assert_eq!(rep.verified, n);

    // Tampering with bundle JSON MUST fail closed!
    let p = tmp.join("dep_kernel_proofs.json");
    let tampered = fs::read_to_string(&p).unwrap().replace("nat_add_zero", "nat_add_hack");
    fs::write(&p, tampered).unwrap();
    let rep_bad = verify_dep_kernel_bundle_dir(&tmp).expect("verify tampered");
    assert!(!rep_bad.ok, "tampered dep-kernel bundle MUST fail closed");
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn dep_kernel_rejects_non_positive_non_terminating_and_unsound_elim() {
    let mut env = KernelEnv::new();
    env.add_std_prelude().expect("prelude");

    // 1. Adversarial: Non-positive inductive `Bad : Type 0` with `mk : (Bad -> False) -> Bad` MUST FAIL!
    let bad_ind = InductiveDecl {
        name: "Bad".into(),
        level_params: vec![],
        num_params: 0,
        ty: Term::type0(),
        ctors: vec![CtorDecl {
            name: "Bad.mk".into(),
            ty: Term::arrow(
                Term::arrow(Term::c("Bad"), Term::c("False")),
                Term::c("Bad"),
            ),
        }],
    };
    let err = env.add_inductive(bad_ind).unwrap_err();
    assert!(
        err.0.contains("strict positivity"),
        "expected strict positivity rejection, got: {}",
        err
    );

    // 2. Adversarial: Non-terminating `Fix`: `fix loop (n : Nat) : Nat := loop n` MUST FAIL!
    let nat = Term::c("Nat");
    let bad_fix = DefDecl {
        name: "loop_inf".into(),
        level_params: vec![],
        ty: Term::arrow(nat.clone(), nat.clone()),
        val: Term::Fix {
            name: "loop_inf".into(),
            rec_arg: 0,
            ty: Box::new(Term::arrow(nat.clone(), nat.clone())),
            body: Box::new(Term::lam(
                "n",
                nat.clone(),
                Term::app(Term::bvar(1), Term::bvar(0)),
            )),
        },
        is_theorem: false,
    };
    let err2 = env.add_def(bad_fix).unwrap_err();
    assert!(
        err2.0.contains("non-terminating"),
        "expected non-terminating rejection, got: {}",
        err2
    );

    // 3. Adversarial: Universe inconsistency `Type 0 : Type 0` MUST FAIL!
    let bad_univ = DefDecl {
        name: "type_in_type".into(),
        level_params: vec![],
        ty: Term::type0(),
        val: Term::type0(),
        is_theorem: false,
    };
    assert!(env.add_def(bad_univ).is_err(), "Type 0 : Type 0 must fail!");

    // 4. Adversarial: Large elimination from `Or` (Prop, 2 ctors) into `Nat` (Type 0) MUST FAIL!
    // `Or.rec` has 0 universe level params because `Or` is NOT a subsingleton -> trying to pass
    // a universe level or returning `Nat` fails closed!
    let bad_or_elim = Term::apps(
        Term::c_levels("Or.rec", vec![Level::one()]),
        [Term::c("True"), Term::c("True")],
    );
    assert!(
        env.infer_type(&LocalCtx::default(), &bad_or_elim).is_err(),
        "large elimination from Or into Type 0 must fail!"
    );

    // 5. Indexed family `Vec (A : Type 0) : Nat -> Type 0` succeeds cleanly!
    let vec_c = Term::c("Vec");
    env.add_inductive(InductiveDecl {
        name: "Vec".into(),
        level_params: vec![],
        num_params: 1,
        ty: Term::pi("A", Term::type0(), Term::arrow(nat.clone(), Term::type0())),
        ctors: vec![
            CtorDecl {
                name: "Vec.nil".into(),
                ty: Term::pi(
                    "A",
                    Term::type0(),
                    Term::apps(vec_c.clone(), [Term::bvar(0), nat_zero()]),
                ),
            },
            CtorDecl {
                name: "Vec.cons".into(),
                ty: Term::pi(
                    "A",
                    Term::type0(),
                    Term::pi(
                        "n",
                        nat.clone(),
                        Term::pi(
                            "hd",
                            Term::bvar(1),
                            Term::pi(
                                "tl",
                                Term::apps(vec_c.clone(), [Term::bvar(2), Term::bvar(1)]),
                                Term::apps(
                                    vec_c.clone(),
                                    [Term::bvar(3), nat_succ(Term::bvar(2))],
                                ),
                            ),
                        ),
                    ),
                ),
            },
        ],
    })
    .expect("indexed Vec family must typecheck cleanly");
}

#[test]
fn dep_kernel_p0_03_rejects_prop_large_elim_with_non_injective_index_terms() {
    let mut env = KernelEnv::new();
    env.add_std_prelude().expect("prelude");
    let nat = Term::c("Nat");

    // 1. Adversarial (P0-03): `P : Nat -> Prop` with `mk : (n : Nat) -> P ((λ _ : Nat, 0) n)`.
    //    Syntactically `((λ _ : Nat, 0) n)` contains `n`, but WHNF reduces it to `Nat.zero`,
    //    so `n` is NOT recoverable from the index! Allowing large elimination into `Type`
    //    would extract `0` vs `1` from two proofs of `P 0` and destroy proof irrelevance!
    let const_zero_lam = Term::lam("_", nat.clone(), nat_zero());
    env.add_inductive(InductiveDecl {
        name: "BadBetaProp".into(),
        level_params: vec![],
        num_params: 0,
        ty: Term::arrow(nat.clone(), Term::prop()),
        ctors: vec![CtorDecl {
            name: "BadBetaProp.mk".into(),
            ty: Term::pi(
                "n",
                nat.clone(),
                Term::app(
                    Term::c("BadBetaProp"),
                    Term::app(const_zero_lam, Term::bvar(0)),
                ),
            ),
        }],
    })
    .expect("inductive BadBetaProp declaration itself is well-typed in Prop");

    match env.entries.get("BadBetaProp.rec") {
        Some(EnvEntry::Recursor(r)) => {
            assert!(
                r.elim_level_param.is_none(),
                "BadBetaProp MUST NOT permit large elimination into Type!"
            );
            assert!(
                r.level_params.is_empty(),
                "non-subsingleton Prop recursor must not bind a motive universe parameter"
            );
        }
        other => panic!("expected BadBetaProp.rec recursor, got {:?}", other),
    }
    let bad_elim_to_type = Term::c_levels("BadBetaProp.rec", vec![Level::one()]);
    assert!(
        env.infer_type(&LocalCtx::default(), &bad_elim_to_type).is_err(),
        "eliminating BadBetaProp into Type 0 MUST be rejected"
    );

    // 2. Adversarial: opaque function parameter `g : Nat -> Nat` in return index `g n`
    //    is NOT guaranteed injective (`g` could be constant `λ _, 0`), so MUST NOT large-eliminate!
    env.add_inductive(InductiveDecl {
        name: "BadAppProp".into(),
        level_params: vec![],
        num_params: 1,
        ty: Term::pi(
            "g",
            Term::arrow(nat.clone(), nat.clone()),
            Term::arrow(nat.clone(), Term::prop()),
        ),
        ctors: vec![CtorDecl {
            name: "BadAppProp.mk".into(),
            ty: Term::pi(
                "g",
                Term::arrow(nat.clone(), nat.clone()),
                Term::pi(
                    "n",
                    nat.clone(),
                    Term::apps(
                        Term::c("BadAppProp"),
                        [Term::bvar(1), Term::app(Term::bvar(1), Term::bvar(0))],
                    ),
                ),
            ),
        }],
    })
    .expect("BadAppProp declaration itself is well-typed in Prop");

    match env.entries.get("BadAppProp.rec") {
        Some(EnvEntry::Recursor(r)) => {
            assert!(
                r.elim_level_param.is_none(),
                "BadAppProp with opaque index `g n` MUST NOT permit large elimination!"
            );
        }
        other => panic!("expected BadAppProp.rec recursor, got {:?}", other),
    }

    // 3. Positive control: genuine injective constructor index `GoodSuccProp.mk : (n : Nat) -> GoodSuccProp (Nat.succ n)`
    //    (and standard `Eq` / `Acc`) MUST still permit large elimination into `Type`!
    env.add_inductive(InductiveDecl {
        name: "GoodSuccProp".into(),
        level_params: vec![],
        num_params: 0,
        ty: Term::arrow(nat.clone(), Term::prop()),
        ctors: vec![CtorDecl {
            name: "GoodSuccProp.mk".into(),
            ty: Term::pi(
                "n",
                nat.clone(),
                Term::app(Term::c("GoodSuccProp"), nat_succ(Term::bvar(0))),
            ),
        }],
    })
    .expect("GoodSuccProp must typecheck");

    match env.entries.get("GoodSuccProp.rec") {
        Some(EnvEntry::Recursor(r)) => {
            assert!(
                r.elim_level_param.is_some(),
                "GoodSuccProp with injective constructor index `Nat.succ n` should permit large elimination"
            );
        }
        other => panic!("expected GoodSuccProp.rec recursor, got {:?}", other),
    }
    let ok_elim = Term::c_levels("GoodSuccProp.rec", vec![Level::one()]);
    assert!(
        env.infer_type(&LocalCtx::default(), &ok_elim).is_ok(),
        "GoodSuccProp.rec.{{1}} into Type 0 must typecheck"
    );
    match env.entries.get("Eq.rec") {
        Some(EnvEntry::Recursor(r)) => {
            assert!(r.elim_level_param.is_some(), "Eq must retain large elim")
        }
        other => panic!("expected Eq.rec, got {:?}", other),
    }

    // 4. P0-03 Round-2 regression: universe-polymorphic `Bit.{u} : Sort u` with 2 nullary
    //    constructors can specialize `u = 0` (`Prop`), so it MUST NOT permit unrestricted
    //    large elimination into `Type` / `Nat`!
    let u = Level::param("u");
    env.add_inductive(InductiveDecl {
        name: "Bit".into(),
        level_params: vec!["u".into()],
        num_params: 0,
        ty: Term::Sort(u.clone()),
        ctors: vec![
            CtorDecl {
                name: "Bit.b0".into(),
                ty: Term::c_levels("Bit", vec![u.clone()]),
            },
            CtorDecl {
                name: "Bit.b1".into(),
                ty: Term::c_levels("Bit", vec![u.clone()]),
            },
        ],
    })
    .expect("Bit.{u} : Sort u declaration itself is well-typed");
    match env.entries.get("Bit.rec") {
        Some(EnvEntry::Recursor(r)) => {
            assert!(
                r.elim_level_param.is_none(),
                "P0-03: universe-polymorphic `Bit.{{u}} : Sort u` (2 ctors) MUST restrict elimination to Prop!"
            );
        }
        other => panic!("expected Bit.rec, got {:?}", other),
    }
    // Attempting to instantiate `Bit.rec` with an extra universe argument for large elimination MUST fail!
    let bad_bit_elim = Term::c_levels("Bit.rec", vec![Level::one(), Level::zero()]);
    assert!(
        env.infer_type(&LocalCtx::default(), &bad_bit_elim).is_err(),
        "P0-03: Bit.rec MUST NOT accept a Type elimination universe!"
    );

    // 5. P0-03 Round-2 regression: universe-polymorphic constructor `PolyWrap.{u} : (A : Sort u) -> A -> Sort u`
    //    instantiated at `u = 0` (`Prop`) is NOT injective — `BadPolyIdx` wrapping `n : Nat`
    //    inside a universe-polymorphic index that could specialize to `Prop` MUST NOT large-elim!
    env.add_inductive(InductiveDecl {
        name: "PolyBox".into(),
        level_params: vec!["u".into()],
        num_params: 1,
        ty: Term::pi("A", Term::Sort(u.clone()), Term::Sort(u.clone())),
        ctors: vec![CtorDecl {
            name: "PolyBox.mk".into(),
            ty: Term::pi(
                "A",
                Term::Sort(u.clone()),
                Term::pi(
                    "x",
                    Term::bvar(0),
                    Term::app(Term::c_levels("PolyBox", vec![u.clone()]), Term::bvar(1)),
                ),
            ),
        }],
    })
    .expect("PolyBox.{u} well-typed");
    // Even with 1 ctor, `PolyBox.{u}` has non-Prop field `x : A` (not recoverable from index) and
    // can specialize to `Prop` (`u = 0`), so `PolyBox.rec` MUST restrict elimination!
    match env.entries.get("PolyBox.rec") {
        Some(EnvEntry::Recursor(r)) => {
            assert!(
                r.elim_level_param.is_none(),
                "P0-03: `PolyBox.{{u}} : (A : Sort u) -> Sort u` with unrecoverable field MUST restrict elimination!"
            );
        }
        other => panic!("expected PolyBox.rec, got {:?}", other),
    }

    // 6. P0-03 Round-3 regression: Constructor return-head universe mismatch permits `False`!
    //    `BadUniv.{u} : Sort (u+1)` with `mk.{u} : (A : Sort u) -> (x y : A) -> (P : A -> Prop) -> P x -> (P y -> False) -> BadUniv.{0}`
    //    MUST be rejected because the return head instantiates `u` to `0` instead of `Level::Param("u")`!
    let bad_univ_ctor = Term::pi(
        "A",
        Term::Sort(u.clone()),
        Term::pi(
            "x",
            Term::bvar(0),
            Term::pi(
                "y",
                Term::bvar(1),
                Term::pi(
                    "P",
                    Term::arrow(Term::bvar(2), Term::prop()),
                    Term::pi(
                        "h",
                        Term::app(Term::bvar(0), Term::bvar(2)),
                        Term::arrow(
                            Term::arrow(Term::app(Term::bvar(1), Term::bvar(2)), Term::c("False")),
                            Term::c_levels("BadUniv", vec![Level::zero()]),
                        ),
                    ),
                ),
            ),
        ),
    );
    assert!(
        env.add_inductive(InductiveDecl {
            name: "BadUniv".into(),
            level_params: vec!["u".into()],
            num_params: 0,
            ty: Term::Sort(Level::succ(u.clone())),
            ctors: vec![CtorDecl {
                name: "BadUniv.mk".into(),
                ty: bad_univ_ctor,
            }],
        })
        .is_err(),
        "P0-03: constructor returning `BadUniv.{{0}}` instead of `BadUniv.{{u}}` MUST be rejected!"
    );

    // 7. P0-03 Round-3 regression: Recursive field instantiating `BadRecUniv.{0}` inside `BadRecUniv.{u}`
    //    MUST also be rejected!
    assert!(
        env.add_inductive(InductiveDecl {
            name: "BadRecUniv".into(),
            level_params: vec!["u".into()],
            num_params: 0,
            ty: Term::Sort(Level::succ(u.clone())),
            ctors: vec![CtorDecl {
                name: "BadRecUniv.mk".into(),
                ty: Term::arrow(
                    Term::c_levels("BadRecUniv", vec![Level::zero()]),
                    Term::c_levels("BadRecUniv", vec![u.clone()]),
                ),
            }],
        })
        .is_err(),
        "P0-03: recursive field referencing `BadRecUniv.{{0}}` instead of `BadRecUniv.{{u}}` MUST be rejected!"
    );
}
