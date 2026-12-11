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
