/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/CompositionAssociativity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.Sites.Cohomology.InternalHom.CompositionMorphism

/-!
# Composition of sections of internal Hom complexes is associative and unital

On a ringed site, the composition of homogeneous local sections of `SheafHom(L, M)` and
`SheafHom(K, L)` is the composition of cochains. It is associative, and the identity is a two-sided
unit. The total degree is an argument of the composition, so that no equality of degrees enters the
statements.

## Main definitions

* `AlgebraicGeometry.RingedSite.idSection`: the identity as a section of `SheafHom(E, E)`.
* `AlgebraicGeometry.RingedSite.ofHomSection`: a morphism of complexes `K ⟶ I` as a section of
  `SheafHom(K, I)`.

## Main results

* `AlgebraicGeometry.RingedSite.compositionSection_assoc`: composition is associative.
* `AlgebraicGeometry.RingedSite.compositionSection_idSection_left`,
  `AlgebraicGeometry.RingedSite.compositionSection_idSection_right`: the unit laws.

## References

* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
* [Stacks Project, Tag 0A91](https://stacks.math.columbia.edu/tag/0A91)
-/

@[expose] public noncomputable section

open CategoryTheory CochainComplex.HomComplex DCAG.SheafOfModules.Tensor Opposite

universe u

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms

section Associativity

variable {K L M N : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}

/-- Composition of homogeneous local sections is associative. -/
theorem compositionSection_assoc (U : X.C) (i j k m₁ m₂ n : ℤ)
    (h₁ : i + j = m₁) (h₂ : j + k = m₂) (hn : m₁ + k = n) (hn' : i + m₂ = n)
    (x : ((sheafHomComplex X M N).obj.X i).val.obj (op U))
    (y : ((sheafHomComplex X L M).obj.X j).val.obj (op U))
    (z : ((sheafHomComplex X K L).obj.X k).val.obj (op U)) :
    compositionSection X U m₁ k n hn (compositionSection X U i j m₁ h₁ x y) z =
      compositionSection X U i m₂ n hn' x (compositionSection X U j k m₂ h₂ y z) := by
  refine ((sheafHomComplex X K N).sectionsEquiv U n).injective ?_
  simp only [compositionSection_cochain, compositionCochain]
  exact (Cochain.comp_assoc ((sheafHomComplex X K L).sectionsEquiv U k z)
    ((sheafHomComplex X L M).sectionsEquiv U j y)
    ((sheafHomComplex X M N).sectionsEquiv U i x)
    (by lia) (by lia) (by lia)).symm

end Associativity

section Unit

variable {K M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}

/-- The identity as a section of degree zero of `SheafHom(E, E)` over `U`. -/
def idSection
    (E : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (U : X.C) :
    ((sheafHomComplex X E E).obj.X 0).val.obj (op U) :=
  ((sheafHomComplex X E E).sectionsEquiv U 0).symm (Cochain.ofHom (𝟙 (restrictComplex X E U)))

/-- The cochain of the identity section is the identity. -/
theorem sectionsEquiv_idSection
    (E : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (U : X.C) :
    (sheafHomComplex X E E).sectionsEquiv U 0 (idSection X E U) =
      Cochain.ofHom (𝟙 (restrictComplex X E U)) :=
  ((sheafHomComplex X E E).sectionsEquiv U 0).apply_symm_apply _

/-- The identity section is a left unit for composition. -/
theorem compositionSection_idSection_left (U : X.C) (q : ℤ)
    (γ : ((sheafHomComplex X K M).obj.X q).val.obj (op U)) :
    compositionSection X U 0 q q (zero_add q) (idSection X M U) γ = γ := by
  refine ((sheafHomComplex X K M).sectionsEquiv U q).injective ?_
  rw [compositionSection_cochain, compositionCochain, sectionsEquiv_idSection,
    Cochain.comp_id]

/-- The identity section is a right unit for composition. -/
theorem compositionSection_idSection_right (U : X.C) (p : ℤ)
    (β : ((sheafHomComplex X K M).obj.X p).val.obj (op U)) :
    compositionSection X U p 0 p (add_zero p) β (idSection X K U) = β := by
  refine ((sheafHomComplex X K M).sectionsEquiv U p).injective ?_
  rw [compositionSection_cochain, compositionCochain, sectionsEquiv_idSection,
    Cochain.id_comp]

/-- A section whose cochain is a morphism `φ` has the values of `φ`. -/
private theorem applyHomSectionOver_eq_of_sectionsEquiv (U W : X.C) (i : W ⟶ U) (p : ℤ)
    (s : ((sheafHomComplex X K M).obj.X 0).val.obj (op U))
    (φ : restrictComplex X K U ⟶ restrictComplex X M U)
    (hs : (sheafHomComplex X K M).sectionsEquiv U 0 s = Cochain.ofHom φ)
    (x : (K.X p).val.obj (op W)) :
    applyHomSectionOver X (sheafHomComplex X K M) U W i 0 p p (add_zero p) s x =
      (φ.f p).val.app (op (Over.mk i)) x := by
  change (((sheafHomComplex X K M).sectionsEquiv U 0 s).v p p
    (add_zero p)).val.app (op (Over.mk i)) x = _
  rw [hs, Cochain.ofHom_v]

/-- A section whose cochain is a morphism is a cocycle. -/
private theorem d_eq_zero_of_sectionsEquiv (U : X.C)
    (s : ((sheafHomComplex X K M).obj.X 0).val.obj (op U))
    (φ : restrictComplex X K U ⟶ restrictComplex X M U)
    (hs : (sheafHomComplex X K M).sectionsEquiv U 0 s = Cochain.ofHom φ) :
    ((sheafHomComplex X K M).obj.d 0 1).val.app (op U) s = 0 := by
  refine ((sheafHomComplex X K M).sectionsEquiv U 1).injective ?_
  rw [(sheafHomComplex X K M).sectionsEquiv_d U 0 1 s, hs, δ_ofHom, map_zero]

/-- The values of the identity section. -/
theorem applyHomSectionOver_idSection
    (E : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (U W : X.C) (i : W ⟶ U) (p : ℤ) (x : (E.X p).val.obj (op W)) :
    applyHomSectionOver X (sheafHomComplex X E E) U W i 0 p p (add_zero p)
        (idSection X E U) x = x :=
  applyHomSectionOver_eq_of_sectionsEquiv X U W i p _ _ (sectionsEquiv_idSection X E U) x

/-- The identity section is compatible with restriction. -/
theorem idSection_restrict
    (E : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    {U V : X.C} (g : V ⟶ U) :
    ((sheafHomComplex X E E).obj.X 0).val.map g.op (idSection X E U) = idSection X E V := by
  refine homSection_ext X (sheafHomComplex X E E) V 0 fun p q hpq W i x ↦ ?_
  obtain rfl : q = p := by lia
  rw [← applyHomSectionOver_restrict_comp, applyHomSectionOver_idSection,
    applyHomSectionOver_idSection]

/-- The identity section is a cocycle. -/
theorem d_idSection
    (E : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (U : X.C) :
    ((sheafHomComplex X E E).obj.d 0 1).val.app (op U) (idSection X E U) = 0 :=
  d_eq_zero_of_sectionsEquiv X U _ _ (sectionsEquiv_idSection X E U)

end Unit

section OfHom

variable {K I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}

/-- A morphism of complexes `κ : K ⟶ I` as a section of degree zero of `SheafHom(K, I)` over `U`. -/
def ofHomSection (κ : K ⟶ I) (U : X.C) : ((sheafHomComplex X K I).obj.X 0).val.obj (op U) :=
  ((sheafHomComplex X K I).sectionsEquiv U 0).symm (Cochain.ofHom (restrictComplexMap X U κ))

/-- The cochain of `ofHomSection X κ U` is the restriction of `κ`. -/
theorem sectionsEquiv_ofHomSection (κ : K ⟶ I) (U : X.C) :
    (sheafHomComplex X K I).sectionsEquiv U 0 (ofHomSection X κ U) =
      Cochain.ofHom (restrictComplexMap X U κ) :=
  ((sheafHomComplex X K I).sectionsEquiv U 0).apply_symm_apply _

/-- The values of the section `ofHomSection X κ U` are those of `κ`. -/
theorem applyHomSectionOver_ofHomSection (κ : K ⟶ I) (U W : X.C) (i : W ⟶ U) (p : ℤ)
    (x : (K.X p).val.obj (op W)) :
    applyHomSectionOver X (sheafHomComplex X K I) U W i 0 p p (add_zero p)
        (ofHomSection X κ U) x = (κ.f p).val.app (op W) x :=
  applyHomSectionOver_eq_of_sectionsEquiv X U W i p _ _ (sectionsEquiv_ofHomSection X κ U) x

/-- `ofHomSection` is compatible with restriction. -/
theorem ofHomSection_restrict (κ : K ⟶ I) {U V : X.C} (g : V ⟶ U) :
    ((sheafHomComplex X K I).obj.X 0).val.map g.op (ofHomSection X κ U) =
      ofHomSection X κ V := by
  refine homSection_ext X (sheafHomComplex X K I) V 0 fun p q hpq W i x ↦ ?_
  obtain rfl : q = p := by lia
  rw [← applyHomSectionOver_restrict_comp, applyHomSectionOver_ofHomSection,
    applyHomSectionOver_ofHomSection]

/-- `ofHomSection X κ U` is a cocycle. -/
theorem d_ofHomSection (κ : K ⟶ I) (U : X.C) :
    ((sheafHomComplex X K I).obj.d 0 1).val.app (op U) (ofHomSection X κ U) = 0 :=
  d_eq_zero_of_sectionsEquiv X U _ _ (sectionsEquiv_ofHomSection X κ U)

/-- The identity section of `I` precomposed with `κ` is the section of `κ`. -/
theorem homMap_idSection_precomp (κ : K ⟶ I) (U : X.C) :
    ((homMap X κ (𝟙 I)).f 0).val.app (op U) (idSection X I U) = ofHomSection X κ U := by
  refine homSection_ext X (sheafHomComplex X K I) U 0 fun p q hpq W i x ↦ ?_
  obtain rfl : q = p := by lia
  rw [applyHomSectionOver_homMap, applyHomSectionOver_idSection,
    applyHomSectionOver_ofHomSection, HomologicalComplex.id_f]
  simp

/-- The identity section of `K` postcomposed with `κ` is the section of `κ`. -/
theorem homMap_idSection_postcomp (κ : K ⟶ I) (U : X.C) :
    ((homMap X (𝟙 K) κ).f 0).val.app (op U) (idSection X K U) = ofHomSection X κ U := by
  refine homSection_ext X (sheafHomComplex X K I) U 0 fun p q hpq W i x ↦ ?_
  obtain rfl : q = p := by lia
  rw [applyHomSectionOver_homMap, applyHomSectionOver_idSection,
    applyHomSectionOver_ofHomSection, HomologicalComplex.id_f]
  simp

/-- Composition on the right with the section of `κ` is precomposition with `κ`. -/
theorem compositionSection_ofHomSection (κ : K ⟶ I)
    (M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (U : X.C) (p : ℤ)
    (β : ((sheafHomComplex X I M).obj.X p).val.obj (op U)) :
    compositionSection X U p 0 p (add_zero p) β (ofHomSection X κ U) =
      ((homMap X κ (𝟙 M)).f p).val.app (op U) β := by
  refine homSection_ext X (sheafHomComplex X K M) U p fun r t hrt V i x ↦ ?_
  rw [compositionSection_applyOver X U V i p 0 p r r t (add_zero p) (add_zero r) hrt
      β (ofHomSection X κ U) x,
    applyHomSectionOver_ofHomSection,
    applyHomSectionOver_homMap X κ (𝟙 M) U V i p r t hrt β x,
    HomologicalComplex.id_f]
  simp

/-- Composition on the left with the section of `κ` is postcomposition with `κ`. -/
theorem ofHomSection_compositionSection (κ : K ⟶ I)
    (A : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (U : X.C) (q : ℤ)
    (γ : ((sheafHomComplex X A K).obj.X q).val.obj (op U)) :
    compositionSection X U 0 q q (zero_add q) (ofHomSection X κ U) γ =
      ((homMap X (𝟙 A) κ).f q).val.app (op U) γ := by
  refine homSection_ext X (sheafHomComplex X A I) U q fun r t hrt V i x ↦ ?_
  rw [compositionSection_applyOver X U V i 0 q q r t t (zero_add q) hrt (add_zero t)
      (ofHomSection X κ U) γ x,
    applyHomSectionOver_ofHomSection,
    applyHomSectionOver_homMap X (𝟙 A) κ U V i q r t hrt γ x,
    HomologicalComplex.id_f]
  simp

end OfHom

end AlgebraicGeometry.RingedSite

end
