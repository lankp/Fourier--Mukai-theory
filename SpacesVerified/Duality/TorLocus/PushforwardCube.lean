/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Mates.ThetaPasting
import FourierMukai.Tags.Attribute

/-!
# The base change map `β` along a cube (Neeman, proof of Lemma 6.7)

Neeman, *An improvement on the base-change theorem and the functor f^!*, arXiv:1406.7599
([Nee23]), proof of **Lemma 6.7**, items (iv) and (v): for a cube of commutative squares whose
vertical edges are `θ_X : Xt ⟶ X`, `θ_Z : Zt ⟶ Z`, `θ_W : Wt ⟶ W`, `θ_Y : Yt ⟶ Y`, the base change
map `β : Lu^*g^× ⟶ f^×Lv^*` of the bottom face, evaluated at a direct image `Rθ_{Z*}Q`, is the
direct image under `Rθ_{W*}` of the base change map `β̃` of the top face at `Q`, through the
canonical maps of the side faces (`beta_app_push`).  In Neeman's words: "flat base-change for the
concentrated maps … and a diagram chase".

The statement and proof live in the abstract setting of `PullPushData`
(`FourierMukai/Prelim/BaseChangeMates.lean`), where `θ`, `ξ` and `β` are mates; the chase is
* `eq_beta_app_of_counit`: `β_□` is determined by its transpose under `Rp'_* ⊣ (p')^×`;
* `push_map_xi_app_comp_counit`: `ξ_□` is compatible with the traces;
* `theta_cube_key`, `theta_cube`: the cube identity of the `^*`-`_*` base change maps, from
  GL26 Lemma 7.17 (`theta_vert_comp_app`) applied to the two decompositions of a face of the cube.

No inputs.
-/

namespace RelativeFM.BaseChangeMates.PullPushData

open CategoryTheory Functor

universe v u v₁ u₁

variable {S : Type u} [Category.{v} S] (P : PullPushData.{v, u, v₁, u₁} S)

section Characterization

variable {X' X Z' Z : S} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}
  {Cp : P.obj Z ⥤ P.obj X} {Cp' : P.obj Z' ⥤ P.obj X'}

/-- `β_□` is characterized by its transpose under `Rp'_* ⊣ (p')^×`: a morphism
`φ : L(q')^* p^× d ⟶ (p')^× Lq^* d` with `θ ≫ Rp'_* φ ≫ Tr = Lq^* Tr` is `β_□` at `d`. -/
theorem eq_beta_app_of_counit (sq : CommSq p' q' q p) (cp : P.push p ⊣ Cp)
    (cp' : P.push p' ⊣ Cp') [IsIso (P.theta sq)] (d : P.obj Z)
    (φ : (P.pull q').obj (Cp.obj d) ⟶ Cp'.obj ((P.pull q).obj d))
    (hφ : (P.theta sq).app (Cp.obj d) ≫ (P.push p').map φ ≫ cp'.counit.app ((P.pull q).obj d) =
      (P.pull q).map (cp.counit.app d)) :
    φ = (P.beta sq cp cp').app d := by
  apply (cp'.homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit]
  have hb := mateEquiv_counit cp cp' (inv (P.theta sq)) d
  rw [← cancel_epi ((P.theta sq).app (Cp.obj d)), hφ]
  change _ = (P.theta sq).app (Cp.obj d) ≫
    (P.push p').map ((mateEquiv cp cp' (inv (P.theta sq))).app d) ≫ cp'.counit.app _
  rw [hb, ← NatTrans.comp_app_assoc, IsIso.hom_inv_id, NatTrans.id_app, Category.id_comp]

/-- `ξ_□ : Rq'_*(p')^× ⟶ p^× Rq_*` is compatible with the traces: `Rp_*` of `ξ_□` followed by the
trace of `p` is the exchange `Rp_* Rq'_* ⟶ Rq_* Rp'_*` (the mate of `θ_□`) followed by `Rq_*` of the
trace of `p'`. -/
theorem push_map_xi_app_comp_counit (sq : CommSq p' q' q p) (cp : P.push p ⊣ Cp)
    (cp' : P.push p' ⊣ Cp') (K : P.obj Z') :
    (P.push p).map ((P.xi sq cp cp').app K) ≫ cp.counit.app ((P.push q).obj K) =
      (mateEquiv (P.adj q') (P.adj q) (P.theta sq)).app (Cp'.obj K) ≫
        (P.push q).map (cp'.counit.app K) := by
  apply ((P.adj q).homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  have h := conjugateEquiv_counit ((P.adj q').comp cp') (cp.comp (P.adj q)) (P.theta sq) K
  simp only [Adjunction.comp_counit_app, Functor.comp_map] at h
  rw [xi, h, Adjunction.counit_naturality]
  have hm := mateEquiv_counit (P.adj q') (P.adj q) (P.theta sq) (Cp'.obj K)
  rw [reassoc_of% hm]
  rfl

end Characterization

/-- `θ_□` along equal horizontal morphisms, with the transport made explicit. -/
theorem theta_app_eq_of_eq {X' X Z' Z : S} {p : X ⟶ Z} {q₁ q₂ : Z' ⟶ Z} {p' : X' ⟶ Z'}
    {q'₁ q'₂ : X' ⟶ X} (hq : q₁ = q₂) (hq' : q'₁ = q'₂) (sq₁ : CommSq p' q'₁ q₁ p)
    (sq₂ : CommSq p' q'₂ q₂ p) (E : P.obj X) :
    (P.theta sq₁).app E = eqToHom (by rw [hq]) ≫ (P.theta sq₂).app E ≫
      (P.push p').map (eqToHom (by rw [hq'])) := by
  subst hq hq'
  simp

section Cube

variable {W X Y Z Wt Xt Yt Zt : S} {u : W ⟶ X} {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z}
  {ut : Wt ⟶ Xt} {ft : Wt ⟶ Yt} {gt : Xt ⟶ Zt} {vt : Yt ⟶ Zt} {θX : Xt ⟶ X} {θZ : Zt ⟶ Z}
  {θW : Wt ⟶ W} {θY : Yt ⟶ Y}
  (sq : CommSq f u v g) (sqt : CommSq ft ut vt gt) (sqX : CommSq gt θX θZ g)
  (sqW : CommSq ft θW θY f) (sqY : CommSq θY vt v θZ) (sqU : CommSq θW ut u θX)

/-- The two decompositions of the rectangle `Wt ⟶ X` over `Yt ⟶ Z` of a cube give the same base
change map `θ` (Lemma 7.17, twice). -/
theorem theta_cube_key (N : P.obj X) :
    (P.pull θY).map ((P.theta sq).app N) ≫ (P.theta sqW).app ((P.pull u).obj N) ≫
        (P.push ft).map ((P.lam sqU).hom.app N) =
      (P.lam sqY).hom.app ((P.push g).obj N) ≫ (P.pull vt).map ((P.theta sqX).app N) ≫
        (P.theta sqt).app ((P.pull θX).obj N) := by
  have h₁ := P.theta_vert_comp_app sqW sq N
  have h₂ := P.theta_vert_comp_app sqt sqX N
  have hc := P.theta_app_eq_of_eq (by rw [sqY.w]) (by rw [sqU.w]) (sqW.vert_comp sq)
    (sqt.vert_comp sqX) N
  rw [h₁, h₂] at hc
  simp only [lam, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, NatTrans.comp_app, eqToHom_app,
    Functor.map_comp, Category.assoc]
  rw [← cancel_epi ((P.pullComp θY v).hom.app ((P.push g).obj N)), Iso.hom_inv_id_app_assoc]
  simp only [Category.assoc] at hc
  rw [reassoc_of% hc]
  simp only [← Functor.map_comp, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- **The cube identity** of the `^*`-`_*` base change maps: through the exchanges
`Rg_* Rθ_{X*} ⟶ Rθ_{Z*} Rg̃_*` and `Rf_* Rθ_{W*} ⟶ Rθ_{Y*} Rf̃_*` (mates of `θ` of the side faces),
`θ_□ ∘ Rf_*θ_U` agrees with `Rθ_{Y*}θ_{top} ∘ θ_Y ∘ Lv^*(exchange)`. -/
theorem theta_cube (M : P.obj Xt) :
    (P.theta sq).app ((P.push θX).obj M) ≫ (P.push f).map ((P.theta sqU).app M) ≫
        (mateEquiv (P.adj θW) (P.adj θY) (P.theta sqW)).app ((P.pull ut).obj M) =
      (P.pull v).map ((mateEquiv (P.adj θX) (P.adj θZ) (P.theta sqX)).app M) ≫
        (P.theta sqY).app ((P.push gt).obj M) ≫ (P.push θY).map ((P.theta sqt).app M) := by
  apply ((P.adj θY).homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  have hW : (P.pull θY).map ((mateEquiv (P.adj θW) (P.adj θY) (P.theta sqW)).app
      ((P.pull ut).obj M)) ≫ (P.adj θY).counit.app ((P.push ft).obj ((P.pull ut).obj M)) =
      (P.theta sqW).app ((P.push θW).obj ((P.pull ut).obj M)) ≫
        (P.push ft).map ((P.adj θW).counit.app ((P.pull ut).obj M)) :=
    mateEquiv_counit (P.adj θW) (P.adj θY) (P.theta sqW) ((P.pull ut).obj M)
  have hU : (P.pull θW).map ((P.theta sqU).app M) ≫ (P.adj θW).counit.app ((P.pull ut).obj M) =
      (P.lam sqU).hom.app ((P.push θX).obj M) ≫ (P.pull ut).map ((P.adj θX).counit.app M) :=
    mateEquiv_counit (P.adj θX) (P.adj θW) (P.lam sqU).hom M
  have hY : (P.pull θY).map ((P.theta sqY).app ((P.push gt).obj M)) ≫
      (P.adj θY).counit.app ((P.pull vt).obj ((P.push gt).obj M)) =
      (P.lam sqY).hom.app ((P.push θZ).obj ((P.push gt).obj M)) ≫
        (P.pull vt).map ((P.adj θZ).counit.app ((P.push gt).obj M)) :=
    mateEquiv_counit (P.adj θZ) (P.adj θY) (P.lam sqY).hom ((P.push gt).obj M)
  have hX : (P.pull θZ).map ((mateEquiv (P.adj θX) (P.adj θZ) (P.theta sqX)).app M) ≫
      (P.adj θZ).counit.app ((P.push gt).obj M) =
      (P.theta sqX).app ((P.push θX).obj M) ≫ (P.push gt).map ((P.adj θX).counit.app M) :=
    mateEquiv_counit (P.adj θX) (P.adj θZ) (P.theta sqX) M
  have hnatW : (P.pull θY).map ((P.push f).map ((P.theta sqU).app M)) ≫
      (P.theta sqW).app ((P.push θW).obj ((P.pull ut).obj M)) =
      (P.theta sqW).app ((P.pull u).obj ((P.push θX).obj M)) ≫
        (P.push ft).map ((P.pull θW).map ((P.theta sqU).app M)) :=
    (P.theta sqW).naturality ((P.theta sqU).app M)
  have hnatY : (P.pull θY).map ((P.pull v).map
      ((mateEquiv (P.adj θX) (P.adj θZ) (P.theta sqX)).app M)) ≫
      (P.lam sqY).hom.app ((P.push θZ).obj ((P.push gt).obj M)) =
      (P.lam sqY).hom.app ((P.push g).obj ((P.push θX).obj M)) ≫
        (P.pull vt).map ((P.pull θZ).map
          ((mateEquiv (P.adj θX) (P.adj θZ) (P.theta sqX)).app M)) :=
    (P.lam sqY).hom.naturality ((mateEquiv (P.adj θX) (P.adj θZ) (P.theta sqX)).app M)
  have hnatt : (P.pull vt).map ((P.push gt).map ((P.adj θX).counit.app M)) ≫
      (P.theta sqt).app M =
      (P.theta sqt).app ((P.pull θX).obj ((P.push θX).obj M)) ≫
        (P.push ft).map ((P.pull ut).map ((P.adj θX).counit.app M)) :=
    (P.theta sqt).naturality ((P.adj θX).counit.app M)
  have hkey := P.theta_cube_key sq sqt sqX sqW sqY sqU ((P.push θX).obj M)
  conv_lhs => rw [hW, reassoc_of% hnatW, ← Functor.map_comp, hU,
    Functor.map_comp, reassoc_of% hkey]
  conv_rhs => rw [Adjunction.counit_naturality, reassoc_of% hY, reassoc_of% hnatY,
    ← Functor.map_comp_assoc, hX, Functor.map_comp_assoc, hnatt]

variable {Cg : P.obj Z ⥤ P.obj X} {Cf : P.obj Y ⥤ P.obj W} {Cgt : P.obj Zt ⥤ P.obj Xt}
  {Cft : P.obj Yt ⥤ P.obj Wt} (cg : P.push g ⊣ Cg) (cf : P.push f ⊣ Cf) (cgt : P.push gt ⊣ Cgt)
  (cft : P.push ft ⊣ Cft)

/-- **The base change map `β` along a cube** (Neeman, arXiv:1406.7599, proof of Lemma 6.7, items
(iv), (v)): for a cube of commutative squares over `θ_Z : Zt ⟶ Z`, the base change map
`β : Lu^* g^× ⟶ f^× Lv^*` of the bottom face at `Rθ_{Z*}Q` is, through the isomorphisms `ξ` of the
side faces over `θ_X`, `θ_W` and the `^*`-`_*` base change maps `θ` of the faces over `θ_Z ∘ v`
and `θ_X ∘ u`, the direct image `Rθ_{W*}` of the base change map `β̃` of the top face at `Q`. -/
@[paper Nee23 "6.7" "the diagram chase (iv), (v), abstract setting"]
theorem beta_app_push [IsIso (P.theta sq)] [IsIso (P.theta sqt)] [IsIso (P.theta sqX)]
    [IsIso (P.theta sqY)] (Q : P.obj Zt) :
    (P.beta sq cg cf).app ((P.push θZ).obj Q) =
      (P.pull u).map ((inv (P.xi sqX cg cgt)).app Q) ≫ (P.theta sqU).app (Cgt.obj Q) ≫
        (P.push θW).map ((P.beta sqt cgt cft).app Q) ≫
          (P.xi sqW cf cft).app ((P.pull vt).obj Q) ≫ Cf.map ((inv (P.theta sqY)).app Q) := by
  symm
  refine P.eq_beta_app_of_counit sq cg cf _ _ ?_
  have hε : (P.push f).map (Cf.map ((inv (P.theta sqY)).app Q)) ≫
      cf.counit.app ((P.pull v).obj ((P.push θZ).obj Q)) =
      cf.counit.app ((P.push θY).obj ((P.pull vt).obj Q)) ≫ (inv (P.theta sqY)).app Q :=
    cf.counit.naturality ((inv (P.theta sqY)).app Q)
  have hW := P.push_map_xi_app_comp_counit sqW cf cft ((P.pull vt).obj Q)
  have hπ : (P.push f).map ((P.push θW).map ((P.beta sqt cgt cft).app Q)) ≫
      (mateEquiv (P.adj θW) (P.adj θY) (P.theta sqW)).app (Cft.obj ((P.pull vt).obj Q)) =
      (mateEquiv (P.adj θW) (P.adj θY) (P.theta sqW)).app ((P.pull ut).obj (Cgt.obj Q)) ≫
        (P.push θY).map ((P.push ft).map ((P.beta sqt cgt cft).app Q)) :=
    (mateEquiv (P.adj θW) (P.adj θY) (P.theta sqW)).naturality ((P.beta sqt cgt cft).app Q)
  have htop : (P.push ft).map ((P.beta sqt cgt cft).app Q) ≫ cft.counit.app ((P.pull vt).obj Q) =
      (inv (P.theta sqt)).app (Cgt.obj Q) ≫ (P.pull vt).map (cgt.counit.app Q) :=
    mateEquiv_counit cgt cft (inv (P.theta sqt)) Q
  have htop' : (P.push θY).map ((P.push ft).map ((P.beta sqt cgt cft).app Q)) ≫
      (P.push θY).map (cft.counit.app ((P.pull vt).obj Q)) =
      (P.push θY).map ((inv (P.theta sqt)).app (Cgt.obj Q)) ≫
        (P.push θY).map ((P.pull vt).map (cgt.counit.app Q)) := by
    rw [← Functor.map_comp, htop, Functor.map_comp]
  have hβ : (P.theta sq).app (Cg.obj ((P.push θZ).obj Q)) ≫
      (P.push f).map ((P.pull u).map ((inv (P.xi sqX cg cgt)).app Q)) =
      (P.pull v).map ((P.push g).map ((inv (P.xi sqX cg cgt)).app Q)) ≫
        (P.theta sq).app ((P.push θX).obj (Cgt.obj Q)) :=
    ((P.theta sq).naturality ((inv (P.xi sqX cg cgt)).app Q)).symm
  have hcube := P.theta_cube sq sqt sqX sqW sqY sqU (Cgt.obj Q)
  have hγ : (P.theta sqY).app ((P.push gt).obj (Cgt.obj Q)) ≫
      (P.push θY).map ((P.pull vt).map (cgt.counit.app Q)) =
      (P.pull v).map ((P.push θZ).map (cgt.counit.app Q)) ≫ (P.theta sqY).app Q :=
    ((P.theta sqY).naturality (cgt.counit.app Q)).symm
  have hX := P.push_map_xi_app_comp_counit sqX cg cgt Q
  have hc : (P.push g).map ((inv (P.xi sqX cg cgt)).app Q) ≫
      (mateEquiv (P.adj θX) (P.adj θZ) (P.theta sqX)).app (Cgt.obj Q) ≫
        (P.push θZ).map (cgt.counit.app Q) = cg.counit.app ((P.push θZ).obj Q) := by
    rw [← hX, ← Functor.map_comp_assoc, ← NatTrans.comp_app, IsIso.inv_hom_id, NatTrans.id_app,
      CategoryTheory.Functor.map_id, Category.id_comp]
  simp only [Functor.map_comp, Category.assoc]
  rw [hε, reassoc_of% hW, reassoc_of% hπ, reassoc_of% htop', reassoc_of% hβ, reassoc_of% hcube]
  rw [← Functor.map_comp_assoc (P.push θY), ← NatTrans.comp_app, IsIso.hom_inv_id,
    NatTrans.id_app]
  erw [CategoryTheory.Functor.map_id]
  rw [Category.id_comp, reassoc_of% hγ, ← NatTrans.comp_app, IsIso.hom_inv_id, NatTrans.id_app]
  erw [Category.comp_id]
  rw [← Functor.map_comp, ← Functor.map_comp, hc]

/-- **Invertibility on an open part descends along the cube** (Neeman, arXiv:1406.7599, proof of
Lemma 6.7): let `ρ : U ⟶ W` and its base change `ρt : Ut ⟶ Wt` along `θ_W` (square `sqρ`, with
invertible `θ`).  If `Lρt^*` of the base change map `β̃` of the top face is invertible at `Q`, then
`Lρ^*` of the base change map `β` of the bottom face is invertible at `Rθ_{Z*}Q`. -/
theorem isIso_pull_map_beta_app_push [IsIso (P.theta sq)] [IsIso (P.theta sqt)]
    [IsIso (P.theta sqX)] [IsIso (P.theta sqY)] [IsIso (P.theta sqU)] [IsIso (P.theta sqW)]
    {U Ut : S} {ρ : U ⟶ W} {ρt : Ut ⟶ Wt} {θU : Ut ⟶ U} (sqρ : CommSq θU ρt ρ θW)
    [IsIso (P.theta sqρ)] (Q : P.obj Zt)
    (h : IsIso ((P.pull ρt).map ((P.beta sqt cgt cft).app Q))) :
    IsIso ((P.pull ρ).map ((P.beta sq cg cf).app ((P.push θZ).obj Q))) := by
  rw [P.beta_app_push sq sqt sqX sqW sqY sqU cg cf cgt cft Q]
  have hn := (P.theta sqρ).naturality ((P.beta sqt cgt cft).app Q)
  have : IsIso ((P.pull ρ).map ((P.push θW).map ((P.beta sqt cgt cft).app Q))) := by
    have e : (P.pull ρ).map ((P.push θW).map ((P.beta sqt cgt cft).app Q)) =
        (P.theta sqρ).app _ ≫ (P.push θU).map ((P.pull ρt).map ((P.beta sqt cgt cft).app Q)) ≫
          inv ((P.theta sqρ).app _) := by
      rw [← Category.assoc, IsIso.eq_comp_inv]
      simpa only [Functor.comp_map] using hn
    rw [e]
    infer_instance
  simp only [Functor.map_comp]
  infer_instance

end Cube

end RelativeFM.BaseChangeMates.PullPushData

#print axioms RelativeFM.BaseChangeMates.PullPushData.beta_app_push
#print axioms RelativeFM.BaseChangeMates.PullPushData.isIso_pull_map_beta_app_push
