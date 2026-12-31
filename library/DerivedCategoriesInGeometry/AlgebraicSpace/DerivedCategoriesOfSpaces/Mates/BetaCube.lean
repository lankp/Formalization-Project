/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.ThetaPasting

/-!
# The `^*`-`^×` base change map at a direct image

Consider a cube of commutative squares whose front face is `W ⟶ X`, `Y ⟶ Z` (with vertical maps
`f : W ⟶ Y`, `g : X ⟶ Z`), whose back face is `W₁ ⟶ X₁`, `Y₁ ⟶ Z₁` (with vertical maps `f₁`, `g₁`),
and whose edges from the back to the front are `tW`, `tX`, `tY`, `tZ`.  In the abstract setting of
[GL26, §7.2] (`PullPushData`), the base change maps of the faces satisfy two hexagons.

## Main results

* `map_xi_app_comp_counit`, `map_beta_app_comp_counit`: `ξ` and `β` followed by the counits;
* `theta_cube_app`: the hexagon of the `^*`-`_*` base change maps `θ` of the front, back, top and
  bottom faces and of the isomorphisms `ρ` of the two side faces;
* `beta_cube_app`: the hexagon which compares the `^*`-`^×` base change map `β` of the front face at
  `RtZ_* M` with `RtW_*` of that of the back face at `M`;
* `isIso_map_beta_app_push_iff`: if the maps `θ` of the six faces are invertible, a functor inverts
  the first if and only if it inverts the second.

## Implementation notes

`θ_front ∘ θ_top` and `θ_bottom ∘ θ_back` are the base change maps of one and the same square, by
pasting in the direction of the direct images (`theta_horiz_comp`, [GL26, Remark 7.18 (2)]); this
gives the first hexagon.  The second is its mate, `β` being the mate of `θ⁻¹` and `ξ` that of `ρ`.

## References

* [GL26, §7.2]

## Tags

base change, mates, adjunction, upper cross functor
-/

public section

namespace DCAG.CategoricalPreliminaries.PullPushData

open CategoryTheory CategoryTheory.Functor

universe v u v₁ u₁

variable {S : Type u} [Category.{v} S] (P : PullPushData.{v, u, v₁, u₁} S)

/-- The `^*`-`_*` base change maps of two squares whose vertical morphisms are equal agree, under
the identifications of the direct images. -/
private theorem theta_app_of_eq {X' X Z' Z : S} {p₁ p₂ : X ⟶ Z} {q : Z' ⟶ Z} {p'₁ p'₂ : X' ⟶ Z'}
    {q' : X' ⟶ X} (h : p₁ = p₂) (h' : p'₁ = p'₂) (s : CommSq p'₁ q' q p₁) (t : CommSq p'₂ q' q p₂)
    (N : P.obj X) :
    (P.theta s).app N ≫ (eqToHom (by rw [h']) : P.push p'₁ ⟶ P.push p'₂).app _ =
      (P.pull q).map ((eqToHom (by rw [h]) : P.push p₁ ⟶ P.push p₂).app N) ≫
        (P.theta t).app N := by
  subst h h'
  simp

/-- **The map `ξ` and the counits**: `ξ` followed by the counit of `Rp_* ⊣ p^×` is `ρ` followed by
the counit of `Rp'_* ⊣ (p')^×`.  Here `ξ`, the right conjugate of `θ` ([GL26, Definition 7.14]), is
the mate of `ρ`, since `θ` is the other mate of `ρ` ([GL26, Lemma-Definition 7.13 (1)]; see
`xi_eq_mateEquiv_rho`). -/
theorem map_xi_app_comp_counit {X' X Z' Z : S} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}
    (sq : CommSq p' q' q p) {Cp : P.obj Z ⥤ P.obj X} {Cp' : P.obj Z' ⥤ P.obj X'}
    (cp : P.push p ⊣ Cp) (cp' : P.push p' ⊣ Cp') (M : P.obj Z') :
    (P.push p).map ((P.xi sq cp cp').app M) ≫ cp.counit.app _ =
      (P.rho sq).hom.app (Cp'.obj M) ≫ (P.push q).map (cp'.counit.app M) := by
  rw [xi_eq_mateEquiv_rho]
  exact mateEquiv_counit cp' cp (P.rho sq).hom M

/-- **The base change map `β` and the counits**: `β` followed by the counit of `Rp'_* ⊣ (p')^×` is
`θ⁻¹` followed by the counit of `Rp_* ⊣ p^×`, `β` being the mate of `θ⁻¹`
([GL26, Lemma-Definition 7.15 (1)]). -/
theorem map_beta_app_comp_counit {X' X Z' Z : S} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'}
    {q' : X' ⟶ X} (sq : CommSq p' q' q p) {Cp : P.obj Z ⥤ P.obj X} {Cp' : P.obj Z' ⥤ P.obj X'}
    (cp : P.push p ⊣ Cp) (cp' : P.push p' ⊣ Cp') [IsIso (P.theta sq)] (M : P.obj Z) :
    (P.push p').map ((P.beta sq cp cp').app M) ≫ cp'.counit.app _ =
      inv ((P.theta sq).app _) ≫ (P.pull q).map (cp.counit.app M) := by
  rw [← NatIso.isIso_inv_app, PullPushData.beta_eq_mateEquiv]
  exact mateEquiv_counit cp cp' (inv (P.theta sq)) M

variable {W X Y Z W₁ X₁ Y₁ Z₁ : S} {f : W ⟶ Y} {u : W ⟶ X} {v : Y ⟶ Z} {g : X ⟶ Z}
  {f₁ : W₁ ⟶ Y₁} {u₁ : W₁ ⟶ X₁} {v₁ : Y₁ ⟶ Z₁} {g₁ : X₁ ⟶ Z₁}
  {tW : W₁ ⟶ W} {tX : X₁ ⟶ X} {tY : Y₁ ⟶ Y} {tZ : Z₁ ⟶ Z}
  (s : CommSq f u v g) (s₁ : CommSq f₁ u₁ v₁ g₁) (sg : CommSq g₁ tX tZ g)
  (sf : CommSq f₁ tW tY f) (sv : CommSq tY v₁ v tZ) (su : CommSq tW u₁ u tX)

/-- **The cube of the `^*`-`_*` base change maps**: under `RtX_* ⋙ Rg_* ≅ Rg₁_* ⋙ RtZ_*` and
`RtW_* ⋙ Rf_* ≅ Rf₁_* ⋙ RtY_*` (the maps `ρ` of the side faces), the composite of the base change
maps `θ` of the bottom and of the back face is that of the front and of the top face. -/
theorem theta_cube_app (N : P.obj X₁) :
    (P.pull v).map ((P.rho sg).hom.app N) ≫ (P.theta sv).app ((P.push g₁).obj N) ≫
        (P.push tY).map ((P.theta s₁).app N) =
      (P.theta s).app ((P.push tX).obj N) ≫ (P.push f).map ((P.theta su).app N) ≫
        (P.rho sf).hom.app ((P.pull u₁).obj N) := by
  have h := P.theta_app_of_eq sg.w.symm sf.w.symm (su.horiz_comp s) (s₁.horiz_comp sv) N
  rw [P.theta_horiz_comp_app su s, P.theta_horiz_comp_app s₁ sv] at h
  have h' := h =≫ (P.pushComp f₁ tY).hom.app ((P.pull u₁).obj N)
  simp only [Category.assoc, Iso.inv_hom_id_app] at h'
  rw [← cancel_epi ((P.pull v).map ((P.pushComp tX g).hom.app N)), P.rho_hom, P.rho_hom]
  simp only [NatTrans.comp_app, ← Functor.map_comp_assoc, Iso.hom_inv_id_app_assoc]
  simp only [Functor.map_comp, Category.assoc]
  simpa only [Functor.comp_obj, Category.comp_id] using h'.symm

/-- The composite of the maps `ξ` of the face `sg`, `β` of the front face and `θ` of the bottom
face, followed by the counit of `Rf_* ⊣ f^×`. -/
theorem map_xi_comp_beta_comp_theta_comp_counit
    {Cg : P.obj Z ⥤ P.obj X} {Cf : P.obj Y ⥤ P.obj W} {Cg₁ : P.obj Z₁ ⥤ P.obj X₁}
    (cg : P.push g ⊣ Cg) (cf : P.push f ⊣ Cf) (cg₁ : P.push g₁ ⊣ Cg₁) [IsIso (P.theta s)]
    (M : P.obj Z₁) :
    (P.push f).map ((P.pull u).map ((P.xi sg cg cg₁).app M)) ≫
        (P.push f).map ((P.beta s cg cf).app ((P.push tZ).obj M)) ≫
          cf.counit.app _ ≫ (P.theta sv).app M =
      inv ((P.theta s).app _) ≫ (P.pull v).map ((P.rho sg).hom.app (Cg₁.obj M)) ≫
        (P.theta sv).app _ ≫ (P.push tY).map ((P.pull v₁).map (cg₁.counit.app M)) := by
  have h₁ := (P.theta sv).naturality (cg₁.counit.app M)
  have h₂ := (P.theta s).naturality ((P.xi sg cg cg₁).app M)
  simp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at h₁ h₂
  rw [reassoc_of% P.map_beta_app_comp_counit s cg cf, ← h₁, IsIso.eq_inv_comp, ← reassoc_of% h₂,
    IsIso.hom_inv_id_assoc, ← Functor.map_comp_assoc, P.map_xi_app_comp_counit,
    Functor.map_comp_assoc]

/-- The composite of the map `β` of the back face and the map `ξ` of the face `sf`, followed by the
counit of `Rf_* ⊣ f^×`. -/
theorem map_beta_comp_xi_comp_counit
    {Cf : P.obj Y ⥤ P.obj W} {Cg₁ : P.obj Z₁ ⥤ P.obj X₁} {Cf₁ : P.obj Y₁ ⥤ P.obj W₁}
    (cf : P.push f ⊣ Cf) (cg₁ : P.push g₁ ⊣ Cg₁) (cf₁ : P.push f₁ ⊣ Cf₁) [IsIso (P.theta s₁)]
    (M : P.obj Z₁) :
    (P.push f).map ((P.push tW).map ((P.beta s₁ cg₁ cf₁).app M)) ≫
        (P.push f).map ((P.xi sf cf cf₁).app ((P.pull v₁).obj M)) ≫ cf.counit.app _ =
      (P.rho sf).hom.app _ ≫ (P.push tY).map (inv ((P.theta s₁).app _)) ≫
        (P.push tY).map ((P.pull v₁).map (cg₁.counit.app M)) := by
  have h₁ := (P.rho sf).hom.naturality ((P.beta s₁ cg₁ cf₁).app M)
  simp only [Functor.comp_map, Functor.comp_obj] at h₁
  rw [P.map_xi_app_comp_counit, reassoc_of% h₁, ← Functor.map_comp, P.map_beta_app_comp_counit,
    Functor.map_comp]

/-- **The cube of the `^*`-`^×` base change maps**: under the maps `ξ` of the side faces and the
base change maps `θ` of the top and of the bottom face, the base change map `β` of the front face at
`RtZ_* M` is the direct image under `tW` of the base change map `β` of the back face at `M`. -/
theorem beta_cube_app {Cg : P.obj Z ⥤ P.obj X} {Cf : P.obj Y ⥤ P.obj W}
    {Cg₁ : P.obj Z₁ ⥤ P.obj X₁} {Cf₁ : P.obj Y₁ ⥤ P.obj W₁} (cg : P.push g ⊣ Cg)
    (cf : P.push f ⊣ Cf) (cg₁ : P.push g₁ ⊣ Cg₁) (cf₁ : P.push f₁ ⊣ Cf₁)
    [IsIso (P.theta s)] [IsIso (P.theta s₁)] (M : P.obj Z₁) :
    (P.pull u).map ((P.xi sg cg cg₁).app M) ≫ (P.beta s cg cf).app ((P.push tZ).obj M) ≫
        Cf.map ((P.theta sv).app M) =
      (P.theta su).app (Cg₁.obj M) ≫ (P.push tW).map ((P.beta s₁ cg₁ cf₁).app M) ≫
        (P.xi sf cf cf₁).app ((P.pull v₁).obj M) := by
  apply (cf.homEquiv _ _).symm.injective
  rw [cf.homEquiv_counit, cf.homEquiv_counit]
  simp only [Functor.map_comp, Category.assoc, Functor.comp_obj]
  have hn := cf.counit.naturality ((P.theta sv).app M)
  simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at hn
  rw [hn, P.map_xi_comp_beta_comp_theta_comp_counit s sg sv cg cf cg₁ M,
    P.map_beta_comp_xi_comp_counit s₁ sf cf cg₁ cf₁ M, IsIso.inv_comp_eq]
  have hc := P.theta_cube_app s s₁ sg sf sv su (Cg₁.obj M)
  rw [← reassoc_of% hc, ← Functor.map_comp_assoc, IsIso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.id_comp]

/-- **The base change map at a direct image, up to isomorphism**: in the situation of
`beta_cube_app`, if the base change maps `θ` of the six faces are invertible, then a functor `F`
inverts the base change map `β` of the front face at `RtZ_* M` if and only if it inverts the direct
image under `tW` of the base change map `β` of the back face at `M`. -/
theorem isIso_map_beta_app_push_iff {C : Type*} [Category* C] (F : P.obj W ⥤ C)
    {Cg : P.obj Z ⥤ P.obj X} {Cf : P.obj Y ⥤ P.obj W}
    {Cg₁ : P.obj Z₁ ⥤ P.obj X₁} {Cf₁ : P.obj Y₁ ⥤ P.obj W₁} (cg : P.push g ⊣ Cg)
    (cf : P.push f ⊣ Cf) (cg₁ : P.push g₁ ⊣ Cg₁) (cf₁ : P.push f₁ ⊣ Cf₁)
    [IsIso (P.theta s)] [IsIso (P.theta s₁)] [IsIso (P.theta sg)] [IsIso (P.theta sf)]
    [IsIso (P.theta sv)] [IsIso (P.theta su)] (M : P.obj Z₁) :
    IsIso (F.map ((P.beta s cg cf).app ((P.push tZ).obj M))) ↔
      IsIso (F.map ((P.push tW).map ((P.beta s₁ cg₁ cf₁).app M))) := by
  have h := congrArg F.map (P.beta_cube_app s s₁ sg sf sv su cg cf cg₁ cf₁ M)
  simp only [Functor.map_comp] at h
  have h₁ := isIso_comp_left_iff (F.map ((P.pull u).map ((P.xi sg cg cg₁).app M)))
    (F.map ((P.beta s cg cf).app ((P.push tZ).obj M)) ≫ F.map (Cf.map ((P.theta sv).app M)))
  rw [h, isIso_comp_left_iff, isIso_comp_right_iff, isIso_comp_right_iff] at h₁
  exact h₁.symm

end DCAG.CategoricalPreliminaries.PullPushData
