# wave14/gl26-prop62-converse — GL26 Thm 5.18, Prop 6.2 ⇐, Thm 1.3 (Fable session)

Read `results/swarm/wave14/00-preamble.md` first.  Branch `wave14/gl26-prop62-converse` from the
latest `formalization`.  Container: the `Spaces` build only.

## Targets, in order

0. **Refactor first** (small, from the §6 report): `Mates.TorIndependentOfFlatInput` and
   `Dbcoh.TorIndependentOfIsFlatLeftInput` are the same statement — keep one, reuse it;
   `RelPerfect.prop_4_5_of_pushReflectsBounded` is the flat case of
   `Dbcoh.isRelativelyPerfect_pull_of_torIndependent` — derive it from that (keep the name and
   statement, pinned or not).  `Properness.Tag08IKInput` / `LP26.Tag08IKInput`: if they state the same
   theorem, unify; if not, say how they differ in their docstrings.  No statement change.
1. **Theorem 5.18** (`thm:adjoint_dqc_for_f-quasi-perfect`), factorized: the adjunction
   `Rf_*(- ⊗^L 𝐑𝓗om(E, f^×𝒪_X)) ⊣ E ⊗^L Lf^*(-)` on `D_qc`, for `f` proper of Noetherian spaces and
   `E` f-quasi-perfect pseudo-coherent, from Prop 5.12 (`proposition_5_12`, proved) and Prop 5.16
   (premise of type `Proposition516Statement`, `Spaces/QuasiPerfectRest/Proposition516.lean`; the
   `gl26-prop512` session is proving it).  Name `theorem_5_18_of`.  Coordinate the shape with the
   `adj518` premise of `Spaces/BaseChangeAdjoints/Transform.lean` (Lemma 9.5, Prop 9.6): it should
   discharge it.
2. **Proposition 6.2 ⇐** (`prop:stacky_all_coincide`): `f`-quasi-perfect ⇒ `f`-perfect for
   `E ∈ D^-_coh`, `f` proper of Noetherian spaces, by GL26's proof (Lemmas 2.22, 5.10, 5.14, the
   compact generator pulled back, Lemma 2.19, Theorem 5.18, Stacks 08H4), with Thm 5.18 entering
   through `theorem_5_18_of`.  Then `proposition_6_2` (both directions) and
   `Statements.theorem_1_3Statement` from it and Prop 6.8, so that the §6 results conditional on
   `h13` (Prop 6.15 (2), (3), Thm 6.16 (5)⇒(1), Cor 1.4, Prop 6.8 ⇐) follow from the single premise
   Prop 5.16.

If a step needs the full build, report at once and take the next target.

## Decisions (30 Nov)

* Theorem 1.3 is not a consequence of Props 6.2 and 6.8 (6.8 ⇐ uses Thm 1.3 (2)⇒(1)): prove its
  (2)⇒(3) by GL26's argument (residual spaces of closed points, 06QZ, 0H1R, 0H1U); results that use
  only Thm 1.3 (3)⇒(1) take Prop 6.2 as their premise instead.
* Prop 6.2 ⇐ by the direct route (Thm 5.18, Lemma 5.10, a compact generator, Lemma 6.1), stated as a
  deviation from GL26's étale localization.
* §5 does not import §9: the helper isos of `Transform.lean` move to `Spaces/QuasiPerfectRest/`.

## Files

`Spaces/QuasiPerfectRest/` (new `Theorem518.lean`), `Spaces/Properness/` (new `Converse.lean` or
the existing Prop 6.2 module), `Spaces/Dbcoh/`, `Spaces/RelPerfect/`, `Spaces/Mates/Inputs.lean` for
the refactor, `Spaces/BaseChangeAdjoints/Transform.lean`, `Spaces.lean`, `Spaces/Audit.lean`, `scripts/axiommath/spaces-imports.txt` if needed.

## Report

Results (number + label), exact statements, files, axioms, the seven steps, deviations, open
points.  Do not edit `COVERAGE.md`.
