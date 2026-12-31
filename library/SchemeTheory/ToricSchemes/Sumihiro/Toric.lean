/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ToricSchemes.AffineNeighbourhood
public import SchemeTheory.ToricSchemes.Sumihiro.Theorem

/-!
# Stable affine neighbourhoods on toric varieties, by Sumihiro's theorem

## Main results

* `DCAG.Toric.exists_isAffineOpen_isStable_splitTorus`.

## References

* [KKMS73] G. Kempf, F. Knudsen, D. Mumford and B. Saint-Donat, *Toroidal embeddings I*, Lecture
  Notes in Mathematics 339 (1973), Chapter I, section 2, Theorems 5 and 6 (i).

## Tags

toric variety, Sumihiro, stable affine open
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace DCAG.Toric

/-- An equivariant morphism commutes with the translations. -/
theorem translate_comp_of_isModHom {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {G X Y : C} [MonObj G] [ModObj G X] [ModObj G Y] (f : X ⟶ Y) (hf : IsModHom G f)
    (p : 𝟙_ C ⟶ G) : ModObj.translate X p ≫ f = f ≫ ModObj.translate Y p := by
  rw [ModObj.comp_translate, show ModObj.translate X p = (toUnit X ≫ p) • 𝟙 X by
    rw [← ModObj.comp_translate, Category.id_comp], Hom.smul_def, Hom.smul_def, Category.assoc]
  refine (congrArg (lift (toUnit X ≫ p) (𝟙 X) ≫ ·) hf.smul_hom).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ ModObj.smul (M := G) (X := Y))
      ((lift_whiskerLeft _ _ f).trans (by rw [Category.id_comp])))

variable {k : Type u} [Field k] [IsAlgClosed k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] {Z : Over (Spec (.of k))} [ModObj (splitTorus k M) Z]

omit [IsAlgClosed k] [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- The translations of a stable open subscheme are the restrictions of those of the ambient
scheme. -/
private theorem translate_overOpen_left_comp_ι (U : Z.left.Opens)
    (hstab : IsStable (splitTorus k M) U)
    (p : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M) :
    letI := hstab.modObj
    (ModObj.translate (overOpen (Z := Z) U) p).left ≫ U.ι =
      U.ι ≫ (ModObj.translate Z p).left := by
  let := hstab.modObj
  have h : ModObj.translate (overOpen (Z := Z) U) p ≫ overOpenι U =
      overOpenι U ≫ ModObj.translate Z p :=
    translate_comp_of_isModHom (overOpenι U) hstab.isModHom_overOpenι p
  exact congrArg (fun f : overOpen (Z := Z) U ⟶ Z ↦ f.left) h

omit [IsAlgClosed k] [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- The image of a stable open subscheme of a stable open subscheme is its own inverse image under
the translations. -/
private theorem translate_preimage_image_ι (U : Z.left.Opens)
    (hstab : IsStable (splitTorus k M) U)
    (hU : ∀ p : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M,
      (ModObj.translate Z p).left ⁻¹ᵁ U = U)
    (W : U.toScheme.Opens)
    (hW : letI := hstab.modObj
      ∀ p : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M,
        (ModObj.translate (overOpen (Z := Z) U) p).left ⁻¹ᵁ W = W)
    (p : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M) :
    (ModObj.translate Z p).left ⁻¹ᵁ (U.ι ''ᵁ W) = U.ι ''ᵁ W := by
  let := hstab.modObj
  have hpt (x : U) : ((ModObj.translate (overOpen (Z := Z) U) p).left x).1 =
      (ModObj.translate Z p).left x.1 :=
    congr($(translate_overOpen_left_comp_ι U hstab p) x)
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩
    have hyU : y ∈ U := by
      rw [← hU p]
      exact (hxy ▸ (x : U).2 : (ModObj.translate Z p).left y ∈ U)
    refine ⟨⟨y, hyU⟩, ?_, rfl⟩
    have h2 : (ModObj.translate (overOpen (Z := Z) U) p).left ⟨y, hyU⟩ = x :=
      Subtype.ext ((hpt _).trans hxy.symm)
    change (⟨y, hyU⟩ : U) ∈ W
    rw [← hW p]
    change (ModObj.translate (overOpen (Z := Z) U) p).left ⟨y, hyU⟩ ∈ W
    rw [h2]
    exact hx
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(ModObj.translate (overOpen (Z := Z) U) p).left x, ?_, hpt x⟩
    rw [← hW p] at hx
    exact hx

/-- A point of a stable open subscheme of a normal variety, which is covered by the translates of
an affine open subscheme, has a stable affine open neighbourhood. -/
private theorem exists_isAffineOpen_isStable_of_stable_open [IsSeparated Z.hom]
    [LocallyOfFiniteType Z.hom] [IsIntegral Z.left] [IsNormal Z.left] [IsNoetherian Z.left]
    (U : Z.left.Opens) (hstab : IsStable (splitTorus k M) U)
    (hU : ∀ p : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M,
      (ModObj.translate Z p).left ⁻¹ᵁ U = U)
    (B : Z.left.Opens) (hB : IsAffineOpen B) (hBU : B ≤ U)
    (hcov : ∀ x ∈ U, ∃ p : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M,
      (ModObj.translate Z p).left x ∈ B)
    (z : Z.left) (hzU : z ∈ U) (hzB : z ∈ B) :
    ∃ W : Z.left.Opens, z ∈ W ∧ IsAffineOpen W ∧ IsStable (splitTorus k M) W := by
  set X := overOpen (Z := Z) U with hX
  let inst : ModObj (splitTorus k M) X := hstab.modObj
  have : Nonempty U := ⟨⟨z, hzU⟩⟩
  have : LocallyOfFiniteType X.hom := inferInstanceAs (LocallyOfFiniteType (U.ι ≫ Z.hom))
  have : IsSeparated X.hom := inferInstanceAs (IsSeparated (U.ι ≫ Z.hom))
  have : IsIntegral X.left := inferInstanceAs (IsIntegral U.toScheme)
  have : IsNormal X.left := inferInstanceAs (IsNormal U.toScheme)
  have : IsLocallyNoetherian X.left := inferInstanceAs (IsLocallyNoetherian U.toScheme)
  have : CompactSpace X.left := isCompact_iff_compactSpace.1
    (TopologicalSpace.NoetherianSpace.isCompact (U : Set Z.left))
  set B' : X.left.Opens := U.ι ⁻¹ᵁ B with hB'
  have : Nonempty B' := ⟨⟨⟨z, hzU⟩, hzB⟩⟩
  have hB'aff : IsAffineOpen B' :=
    hB.preimage_of_isOpenImmersion U.ι (by simpa using hBU)
  have hcov' : ∀ x : X.left, ∃ p : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M,
      (ModObj.translate X p).left x ∈ B' := by
    intro x
    obtain ⟨p, hp⟩ := hcov (x : U).1 (x : U).2
    have hpt : ((ModObj.translate X p).left x).1 = (ModObj.translate Z p).left (x : U).1 :=
      congr($(translate_overOpen_left_comp_ι U hstab p) x)
    exact ⟨p, show ((ModObj.translate X p).left x).1 ∈ B from hpt ▸ hp⟩
  obtain ⟨W, hzW, hW, hWs⟩ := exists_isAffineOpen_isStable_of_forall_translate_mem (M := M) B'
    hB'aff hcov' (⟨z, hzU⟩ : U)
  exact ⟨U.ι ''ᵁ W, ⟨⟨z, hzU⟩, hzW, rfl⟩, hW.image_of_isOpenImmersion U.ι,
    isStable_of_forall_translate_preimage (translate_preimage_image_ι U hstab hU W hWs)⟩

variable (i : splitTorus k M ⟶ Z) [IsToricVariety i]

include i in
/-- **Theorem 6 (i)**: every point of a toric variety over an algebraically closed field has an
affine open neighbourhood that is stable under the split torus. -/
theorem exists_isAffineOpen_isStable_splitTorus (z : Z.left) :
    ∃ W : Z.left.Opens, z ∈ W ∧ IsAffineOpen W ∧ IsStable (splitTorus k M) W := by
  obtain ⟨_, ⟨B, hB, rfl⟩, hzB, -⟩ :=
    Z.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  have hU (p : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M) :
      (ModObj.translate Z p).left ⁻¹ᵁ orbitOpen (M := M) B = orbitOpen (M := M) B := by
    rw [← translateLeft_hom]
    exact translateLeft_preimage_orbitOpen B p
  have : IsVariety k Z.hom := IsToricVariety.toIsVariety (i := i)
  have : IsIntegral Z.left := IsVariety.toIsIntegral (f := Z.hom) (k := k)
  have : IsNormal Z.left := IsToricVariety.toIsNormal (i := i)
  have : LocallyOfFiniteType Z.hom := inferInstance
  have : IsSeparated Z.hom := inferInstance
  have : IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian Z.hom
  have : CompactSpace Z.left := QuasiCompact.compactSpace_of_compactSpace Z.hom
  have : IsNoetherian Z.left := {}
  refine exists_isAffineOpen_isStable_of_stable_open (M := M) (orbitOpen (M := M) B)
    (isStable_of_forall_translate_preimage hU) hU B hB (le_orbitOpen B) (fun x hx ↦ ?_) z
    (le_orbitOpen B hzB) hzB
  obtain ⟨p, hp⟩ := mem_orbitOpen.1 hx
  exact ⟨p, by rwa [translateLeft_hom] at hp⟩

end DCAG.Toric
