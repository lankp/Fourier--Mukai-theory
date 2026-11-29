## Your task: `wave14/gl26-shriek-locality` (Opus, effort: high; warm full-build session)

Goal: the missing step for GL26 Lemmas 2.21, 2.23, 2.24 over algebraic spaces, in `SpacesVerified`
(the full build is kept in your container).  In order, committing each verified piece:

1. **Open locality of `p^×`**: for `p : Y' → X` proper between Noetherian algebraic spaces and an
   open immersion `v : V → X` with base change `v' : p⁻¹V → Y'`, the base change map
   `Lv'^* p^× → (p|)^× Lv^*` (`upperTimesBaseChange`, 0E5D) is an isomorphism on all of `D_qc(X)`.
   Your reduction: with 0E5C it amounts to `p^×` mapping `D_{qc,T}(X)` into `D_{qc,p⁻¹T}(Y')`
   (`T = X ∖ V`), by compact generation of `D_{qc,T}` by perfects supported on `T` (supported 0GFI,
   `Spaces/Supported/`, unconditional in `SpacesVerified/Detecting.lean`).
2. **Independence of the compactification** (Neeman 2023, Construction 9.4): `f^!` and `σ` do not
   depend on the compactification, up to canonical isomorphism.
3. **Lemma 2.21** (`lem:neeman186`, `ρ(f,g)` and its four cases), then **Lemma 2.23**
   (`lem:neeman188`) in full, then the finite-tor-dimension clause of **Lemma 2.24**
   (`lem:neeman189`).

The maintainer has been asked whether GL26 intends a shorter route; if an answer arrives, the
orchestrator forwards it and you switch.  Statements: `manuscripts/GL26/main.tex` §2.3 (Lemmas
2.20–2.24).  Files: `SpacesVerified/Duality/` (new modules), `SpacesVerified.lean`,
`StatementCheckVerified.lean`; you may re-record the `--verified` baseline for additions only.
Seven verification steps.  Push `wave14/gl26-shriek-locality` after each verified piece.
