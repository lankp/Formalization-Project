/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OverField.DualizingComplex
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageDualizing
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.Formalism
public import Preliminaries.Tags.Attribute
public import SchemeTheory.Varieties.Cohomology.KunnethLowDegree.DirectImage
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.SchemeTwistedBaseChange

/-!
# The dualizing complex and proper morphisms

Let $g \colon X \to Y$ be a proper morphism of separated schemes of finite type over a field $k$,
with structure morphisms $h$ and $f$.  The right adjoint $g^\times$ of $\mathbf{R}g_*$ on complexes
with quasi-coherent cohomology is $g^!$ on the bounded below ones; hence
$h^!\mathcal{O}_{\operatorname{Spec}(k)} \cong g^\times f^!\mathcal{O}_{\operatorname{Spec}(k)}$.

For $f \colon Z \to \operatorname{Spec}(k)$ proper, $f^!\mathcal{O}_{\operatorname{Spec}(k)}$ is
$f^\times\mathcal{O}_{\operatorname{Spec}(k)}$, and for proper schemes $Y_1$ and $Y_2$ over $k$ flat
base change gives $p_2^\times\mathcal{O}_{Y_2} \cong
\mathbf{L}p_1^*f_1^!\mathcal{O}_{\operatorname{Spec}(k)}$.

## Main definitions

* `DCAG.FieldKernels.dualizingComplexIsoOfIsProper`: the first isomorphism.

## Main results

* `DCAG.FieldKernels.nonempty_dualizingComplex_iso_twistedStructureSheaf`: the second one.
* `DCAG.FieldKernels.nonempty_twistedStructureSheaf_iso_dualizingComplex`: the complexes
  $p_2^\times\mathcal{O}_{Y_2}$ and $p_1^\times\mathcal{O}_{Y_1}$.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 0A9Y, 0AA0, 0ATX, 0E9U.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory DCAG.Duality

universe u

namespace DCAG.FieldKernels

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (g : X ⟶ Y) {h : X ⟶ Spec (.of k)}
  (f : Y ⟶ Spec (.of k)) [IsProper g] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
  [IsSeparated h] [LocallyOfFiniteType h] [QuasiCompact h]
  [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]

section SmallModel

attribute [local instance] Scheme.Modules.hasDerivedCategory

/-- The isomorphism $g^\times f^!\mathcal{O}_{\operatorname{Spec}(k)} \cong
h^!\mathcal{O}_{\operatorname{Spec}(k)}$ for $h = f \circ g$, in the locally small model of the
derived category. -/
def twistedInverseImageShriekIso (w : g ≫ f = h) :
    ((twistedInverseImage g (isQuasicoherent_homology_derivedPushforward_of_qcqs g)).obj
      ((UpperShriek.nagata.shriek f (isShriekable_of_field f)).obj
        (derivedStructureSheafPlus (Spec (.of k)))).obj).obj ≅
      ((UpperShriek.nagata.shriek h (isShriekable_of_field h)).obj
        (derivedStructureSheafPlus (Spec (.of k)))).obj.obj :=
  (ObjectProperty.ι _).mapIso
    (UpperShriek.twistedInverseImageObjIsoOfIsProper nagataCompactification w
      ⟨inferInstance, ⟨inferInstance, inferInstance⟩, inferInstance⟩ (isShriekable_of_field f)
      (isShriekable_of_field h) (derivedStructureSheafPlus (Spec (.of k)))
      (Iso.refl _) (Iso.refl _))

end SmallModel

attribute [local instance 10000] HasDerivedCategory.standard

/-- **The dualizing complex and proper morphisms**: for a proper morphism $g \colon X \to Y$ of
separated schemes of finite type over a field with structure morphisms $h$ and $f$, the complex
$h^!\mathcal{O}_{\operatorname{Spec}(k)}$ is isomorphic to
$g^\times f^!\mathcal{O}_{\operatorname{Spec}(k)}$. -/
def dualizingComplexIsoOfIsProper (w : g ≫ f = h) :
    dualizingComplex h ≅
      g.twistedDualizingComplex (isDualizingComplex_dualizingComplex f) :=
  (g.twistedInverseImageQcObjIso ⟨dualizingComplex f,
      Scheme.derivedQuasiCoherent_of_isDualizingComplex
        (isDualizingComplex_dualizingComplex f)⟩ ≪≫
    (DCAG.DerivedModel.schemeModulesComparison X).inverse.mapIso
      (g.twistedInverseImageMapIso
        ((DCAG.DerivedModel.schemeModulesComparison Y).counitIso.app _) ≪≫
          twistedInverseImageShriekIso g f w)).symm

/-- For a proper scheme $f \colon Z \to \operatorname{Spec}(k)$, the complex
$f^!\mathcal{O}_{\operatorname{Spec}(k)}$ is the value at $\mathcal{O}_{\operatorname{Spec}(k)}$ of
the right adjoint of $\mathbf{R}f_*$ ([Stacks, Tag 0AA0]). -/
theorem nonempty_dualizingComplex_iso_twistedStructureSheaf {k : Type u} [Field k]
    {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) [AlgebraicGeometry.IsProper f] [CompactSpace Z]
    [QuasiSeparatedSpace Z] :
    Nonempty (dualizingComplex f ≅ f.twistedStructureSheaf.obj) := by
  let S := Spec (CommRingCat.of k)
  let e : (S.quasiCoherentModelEquiv.functor.obj S.structureSheafQc).obj ≅
      (derivedStructureSheafPlus S).obj.obj :=
    (DCAG.DerivedModel.modelCompQIso (HasDerivedCategory.standard S.Modules)
      (Scheme.Modules.hasDerivedCategory S)).app
        ((CochainComplex.singleFunctor S.Modules 0).obj (SheafOfModules.unit S.ringCatSheaf))
  let e' : (derivedStructureSheafPlus S).obj ≅
      S.quasiCoherentModelEquiv.functor.obj S.structureSheafQc :=
    ObjectProperty.isoMk _ e.symm
  let i := (UpperShriek.shriekOfIsoOfIsProper nagataCompactification f
    (isShriekable_of_field f)).app (derivedStructureSheafPlus S)
  let t := AnyModel.twistedInverseImage f (Scheme.Modules.hasDerivedCategory Z)
    (Scheme.Modules.hasDerivedCategory S)
  let c := DCAG.DerivedModel.schemeModulesComparison Z
  exact ⟨c.inverse.mapIso ((ObjectProperty.ι _).mapIso (i ≪≫ t.mapIso e')) ≪≫
    (Iso.isoInverseOfIsoFunctor (Scheme.Modules.schemeModulesComparisonFunctorIso Z)).app _⟩

/-- **Proposition 3.3 (2, last claim)** (`prop:kernels`).

Source statement: "Moreover, there exist isomorphisms $(p_2)^! \mathcal{O}_{Y_2} \cong
\mathbf{L}(p_1)^\ast (f_1)^! \mathcal{O}_{\operatorname{Spec}(k)}$ and $(p_1)^! \mathcal{O}_{Y_1}
\cong \mathbf{L}(p_2)^\ast (f_2)^! \mathcal{O}_{\operatorname{Spec}(k)}$."

**The twisted structure sheaves of the projections**: for proper schemes $Y_1$ and $Y_2$ over
a field $k$, $p_2^\times\mathcal{O}_{Y_2} \cong
\mathbf{L}p_1^*f_1^!\mathcal{O}_{\operatorname{Spec}(k)}$ and $p_1^\times\mathcal{O}_{Y_1} \cong
\mathbf{L}p_2^*f_2^!\mathcal{O}_{\operatorname{Spec}(k)}$ ([Stacks, Tag 0E9U]). -/
@[paper Lan26n "prop:kernels" "(2, last claim)"]
theorem nonempty_twistedStructureSheaf_iso_dualizingComplex {k : Type u} [Field k]
    {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k)) (f₂ : Y₂ ⟶ Spec (.of k)) [IsProper f₁]
    [IsProper f₂] :
    have := isNoetherian_of_locallyOfFiniteType f₁
    have := isNoetherian_of_locallyOfFiniteType f₂
    have := isNoetherian_of_locallyOfFiniteType (Limits.pullback.fst f₁ f₂)
    Nonempty ((Limits.pullback.snd f₁ f₂).twistedStructureSheaf.obj ≅
      (dpull (Limits.pullback.fst f₁ f₂)).obj (dualizingComplex f₁)) ∧
    Nonempty ((Limits.pullback.fst f₁ f₂).twistedStructureSheaf.obj ≅
      (dpull (Limits.pullback.snd f₁ f₂)).obj (dualizingComplex f₂)) := by
  have := isNoetherian_of_locallyOfFiniteType f₁
  have := isNoetherian_of_locallyOfFiniteType f₂
  have := isNoetherian_of_locallyOfFiniteType (Limits.pullback.fst f₁ f₂)
  have := DCAG.KunnethLowDegree.flat_of_spec_field f₁
  have := DCAG.KunnethLowDegree.flat_of_spec_field f₂
  obtain ⟨a⟩ := nonempty_dualizingComplex_iso_twistedStructureSheaf f₁
  obtain ⟨b⟩ := nonempty_dualizingComplex_iso_twistedStructureSheaf f₂
  obtain ⟨i⟩ := IntegralTransform.nonempty_twistedStructureSheaf_snd_iso f₁ f₂
  obtain ⟨j⟩ := IntegralTransform.nonempty_twistedStructureSheaf_fst_iso f₁ f₂
  exact ⟨⟨i ≪≫ (dpull _).mapIso a.symm⟩, ⟨j ≪≫ (dpull _).mapIso b.symm⟩⟩

end DCAG.FieldKernels
