/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.Algebra.Homology.DerivedCategory.TruncationExactFunctor
public import FourierMukai.ForStacks.AlgebraicGeometry.Modules.DerivedProjectionFormula
public import FourierMukai.ForStacks.AlgebraicGeometry.Spaces.RepresentedDerivedTensor
public import FourierMukai.IntegralTransform.Kernels.Defs
public import FourierMukai.IntegralTransform.SchemeQuasiCoherent

/-!
# The Zariski site and the small étale site of a scheme

Let `X` be a scheme, `X_Zar` its Zariski site, and `ε_X` the morphism of ringed topoi from the small
étale site to the Zariski site, whose direct image restricts a sheaf to the open subschemes of `X`.
The functor `Lε_X^*` restricts to an equivalence `D_qc(X_Zar) ⥤ D_qc(X)` with quasi-inverse
`R(ε_X)_*`, and it commutes with cohomology sheaves, truncations, derived tensor products and
cohomology groups.

## Main definitions

* `FourierMukai.AlgebraicSpace.schemeRestriction`: the functor `R(ε_X)_*`.
* `FourierMukai.AlgebraicSpace.schemeAssociatedAdjunction`: the adjunction `Lε_X^* ⊣ R(ε_X)_*`.
* `FourierMukai.AlgebraicSpace.schemeAssociatedStructureIso`: `Lε_X^*𝒪_{X_Zar} ≅ 𝒪_X`.

## Main results

* `FourierMukai.AlgebraicSpace.isEquivalenceOn_dqc_and_isIso_unit_and_isIso_counit`: the equivalence
  on `D_qc` and its quasi-inverse.
* `FourierMukai.AlgebraicSpace.nonempty_uncurry_tensor_comp_schemeAssociated_iso`: derived tensor
  products.
* `FourierMukai.AlgebraicSpace.nonempty_truncation_comp_schemeAssociated_iso`: truncations.
* `FourierMukai.AlgebraicSpace.nonempty_cohomology_schemeAssociated_linearEquiv`: cohomology groups.

## References

* [Lan26m] P. Lank, Lemma 2.5.
* [Stacks Project, Tag 071Q](https://stacks.math.columbia.edu/tag/071Q)
* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver Stacks.DerivedTensor.RingedSite DerivedCategory.TStructure
open FourierMukai.CategoricalPreliminaries FourierMukai.IntegralTransform

namespace FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

section Adjunction

variable {C D : Type*} [Category* C] [Category* D] {F F' : C ⥤ D} {G : D ⥤ C}

/-- Transporting an adjunction along an isomorphism of its left adjoint keeps an invertible
component of the unit invertible. -/
private theorem isIso_unit_app_ofNatIsoLeft (adj : F ⊣ G) (e : F ≅ F') (X : C)
    (_ : IsIso (adj.unit.app X)) : IsIso ((adj.ofNatIsoLeft e).unit.app X) := by
  rw [Adjunction.ofNatIsoLeft_unit_app]
  infer_instance

/-- Transporting an adjunction along an isomorphism of its left adjoint keeps an invertible
component of the counit invertible. -/
private theorem isIso_counit_app_ofNatIsoLeft (adj : F ⊣ G) (e : F ≅ F') (Y : D)
    (_ : IsIso (adj.counit.app Y)) : IsIso ((adj.ofNatIsoLeft e).counit.app Y) := by
  have h : (adj.ofNatIsoLeft e).counit.app Y = e.inv.app (G.obj Y) ≫ adj.counit.app Y := by
    simp [Adjunction.ofNatIsoLeft]
  rw [h]
  infer_instance

/-- An `R`-linear functor `F` with `F(X) ≅ Y` that is bijective on the morphisms `X ⟶ E⟦i⟧`
induces an `R`-linear isomorphism from these to the morphisms `Y ⟶ F(E)⟦i⟧`. -/
private theorem nonempty_linearEquiv_hom_shift (R : Type*) [CommRing R] [Preadditive C]
    [Preadditive D] [Linear R C] [Linear R D] [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D)
    [F.Additive] [F.Linear R] [F.CommShift ℤ] {X E : C} {Y : D} (e : F.obj X ≅ Y)
    (i : ℤ) (h : Function.Bijective fun f : X ⟶ E⟦i⟧ ↦ F.map f) :
    Nonempty ((X ⟶ E⟦i⟧) ≃ₗ[R] (Y ⟶ (F.obj E)⟦i⟧)) :=
  ⟨(LinearEquiv.ofBijective (F.mapLinearMap R) h).trans
    (Linear.homCongr R e ((F.commShiftIso i).app E))⟩

end Adjunction

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (T : BigFppfOver B S hS)

/-- The functor `R(ε_X)_* : D(X) ⥤ D(X_Zar)`, for a scheme `X`: AxiomMath's
`representedZariskiDerivedPushforward`, with values in the derived category of `𝒪_X`-modules. -/
def schemeRestriction :
    D B S hS (schemeSpace T) ⥤ DerivedCategory ((toScheme B S hS).obj T).Modules :=
  representedZariskiDerivedPushforward B S hS T

/-- The adjunction `Lε_X^* ⊣ R(ε_X)_*` ([Stacks, Tag 07A6]), AxiomMath's
`representedZariskiDerivedAdjunction`. -/
def schemeAssociatedAdjunction : schemeAssociated T ⊣ schemeRestriction T :=
  (representedZariskiDerivedAdjunction B S hS T).ofNatIsoLeft
    (representedZariskiDerivedPullbackIsoAssociatedModule T)

/-- The isomorphism `Lε_X^*𝒪_{X_Zar} ≅ 𝒪_X`. -/
def schemeAssociatedStructureIso :
    (schemeAssociated T).obj (Scheme.Modules.structureSheaf ((toScheme B S hS).obj T)) ≅
      structureObj (schemeSpace T) :=
  ((schemeAssociatedModule T).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor
      (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS (schemeSpace T))) 0).mapIso
      (representedAssociatedModuleObjUnitIso B S hS T (schemeSpace T).property)

/-- **Lemma 2.5** (`lem:sites-comparison`), (1), the equivalence: the functor `Lε_X^*` restricts to
an equivalence `D_qc(X_Zar) ⥤ D_qc(X)`, and `R(ε_X)_*` is a quasi-inverse: it maps `D_qc(X)` into
`D_qc(X_Zar)`, and the unit and the counit of `Lε_X^* ⊣ R(ε_X)_*` are isomorphisms on `D_qc`.
This is AxiomMath's `representedZariskiQuasicoherentDerivedEquivalence` ([Stacks, Tag 071Q]).

Source statement: "The functor $\mathbf{L}\varepsilon_X^\ast$ restricts to an equivalence
$D_{\operatorname{qc}}(X_{\textrm{Zar}}) \to D_{\operatorname{qc}}(X)$ with quasi-inverse
$\mathbf{R}(\varepsilon_X)_\ast$. [...]" -/
@[paper Lan26m "lem:sites-comparison-equivalence"]
theorem isEquivalenceOn_dqc_and_isIso_unit_and_isIso_counit :
    IsEquivalenceOn (Stacks.Duality.derivedQuasiCoherent ((toScheme B S hS).obj T))
        (Dqc (schemeSpace T)) (schemeAssociated T) ∧
      (∀ E, Dqc (schemeSpace T) E → Stacks.Duality.derivedQuasiCoherent
        ((toScheme B S hS).obj T) ((schemeRestriction T).obj E)) ∧
      (∀ E, Stacks.Duality.derivedQuasiCoherent ((toScheme B S hS).obj T) E →
        IsIso ((schemeAssociatedAdjunction T).unit.app E)) ∧
      ∀ E, Dqc (schemeSpace T) E → IsIso ((schemeAssociatedAdjunction T).counit.app E) := by
  refine ⟨isEquivalenceOn_dqc_schemeAssociated T,
    fun E hE ↦ isQuasicoherent_homology_representedZariskiDerivedPushforward_obj B S hS T E hE,
    fun E hE ↦ ?_, fun E hE ↦ ?_⟩
  · exact isIso_unit_app_ofNatIsoLeft _ _ E
      (isIso_representedZariskiDerivedAdjunction_unit_app B S hS T E hE)
  · exact isIso_counit_app_ofNatIsoLeft _ _ E
      (isIso_representedZariskiDerivedAdjunction_counit_app B S hS T E hE)

/-- **Lemma 2.5** (`lem:sites-comparison`), (1), cohomology sheaves: there are isomorphisms
`H^i(Lε_X^*E) ≅ ε_X^*H^i(E)`, natural in `E ∈ D(X_Zar)`.

Source statement: "For $E, F \in D(X_{\textrm{Zar}})$, there exist natural isomorphisms
$$\mathcal{H}^i(\mathbf{L}\varepsilon_X^\ast E) \cong \varepsilon_X^\ast\mathcal{H}^i(E),$$
[...]" -/
@[paper Lan26m "lem:sites-comparison-equivalence" "(cohomology sheaves)"]
theorem nonempty_schemeAssociated_comp_homologyFunctor_iso (i : ℤ) :
    Nonempty (schemeAssociated T ⋙ DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS (schemeSpace T))) i ≅
      DerivedCategory.homologyFunctor ((toScheme B S hS).obj T).Modules i ⋙
        schemeAssociatedModule T) :=
  ⟨schemeAssociatedHomologyIso T i⟩

/-- **Lemma 2.5** (`lem:sites-comparison`), (1), derived tensor products: there are isomorphisms
`Lε_X^*(E ⊗^L F) ≅ Lε_X^*E ⊗^L Lε_X^*F`, natural in `E, F ∈ D(X_Zar)` ([Stacks, Tag 07A4]).

Source statement: "For $E, F \in D(X_{\textrm{Zar}})$, there exist natural isomorphisms [...]
$$\mathbf{L}\varepsilon_X^\ast(E \otimes^{\mathbf{L}} F) \cong
\mathbf{L}\varepsilon_X^\ast E \otimes^{\mathbf{L}} \mathbf{L}\varepsilon_X^\ast F.$$" -/
@[paper Lan26m "lem:sites-comparison-equivalence" "(derived tensor products)"]
theorem nonempty_uncurry_tensor_comp_schemeAssociated_iso :
    Nonempty (Functor.uncurry.obj (derivedTensorProductFunctor
          ((toScheme B S hS).obj T).toRingedSpace.sheaf) ⋙ schemeAssociated T ≅
      (schemeAssociated T).prod (schemeAssociated T) ⋙
        Functor.uncurry.obj (tensor (schemeSpace T))) :=
  let e := representedZariskiDerivedPullbackIsoAssociatedModule T
  ⟨Functor.isoWhiskerLeft _ e.symm ≪≫ representedZariskiDerivedPullbackTensorProductIso T ≪≫
    Functor.isoWhiskerRight (NatIso.prod e e) _⟩

/-- **Lemma 2.5** (`lem:sites-comparison`), (1), truncations: the functor `Lε_X^*` commutes with
the truncations `τ^{≤ n}` and `τ^{≥ n}`, naturally.

Source statement: "In particular, $\mathbf{L}\varepsilon_X^\ast$ commutes with the
truncations." -/
@[paper Lan26m "lem:sites-comparison-equivalence" "(truncations)"]
theorem nonempty_truncation_comp_schemeAssociated_iso (n : ℤ) :
    Nonempty (t.truncLE n ⋙ schemeAssociated T ≅ schemeAssociated T ⋙ t.truncLE n) ∧
      Nonempty (t.truncGE n ⋙ schemeAssociated T ≅ schemeAssociated T ⋙ t.truncGE n) :=
  ⟨⟨(schemeAssociatedModule T).mapDerivedCategoryTruncLEIso n⟩,
    ⟨(schemeAssociatedModule T).mapDerivedCategoryTruncGEIso n⟩⟩

/-- **Lemma 2.5** (`lem:sites-comparison`), (1), cohomology groups: for `E ∈ D_qc(X_Zar)` the
functor `Lε_X^*` and the isomorphism `Lε_X^*𝒪_{X_Zar} ≅ 𝒪_X` induce an isomorphism
of `Γ(X, 𝒪_X)`-modules from `H^i(X_Zar, E) = Hom(𝒪_{X_Zar}, E[i])` to
`H^i(X, Lε_X^*E) = Hom(𝒪_X, (Lε_X^*E)[i])`.  A function acts by multiplication, by the linear
structures of `X` as a scheme over `Spec Γ(X, 𝒪_X)`.

Source statement: "Moreover, for $E \in D_{\operatorname{qc}}(X_{\textrm{Zar}})$, we have
$$H^i(X_{\textrm{Zar}}, E) \cong H^i(X, \mathbf{L}\varepsilon_X^\ast E).$$" -/
@[paper Lan26m "lem:sites-comparison-equivalence" "(cohomology groups)"]
theorem nonempty_cohomology_schemeAssociated_linearEquiv
    (E : DerivedCategory ((toScheme B S hS).obj T).Modules)
    (hE : Stacks.Duality.derivedQuasiCoherent ((toScheme B S hS).obj T) E) (i : ℤ) :
    letI : Linear Γ((toScheme B S hS).obj T, ⊤)
        (Scheme.Modules.Sheaves ((toScheme B S hS).obj T)) :=
      modulesLinear _ (Over.mk ((toScheme B S hS).map (𝟙 T) ≫ ((toScheme B S hS).obj T).toSpecΓ))
    letI := modulesLinearOver Γ((toScheme B S hS).obj T, ⊤) ((toScheme B S hS).obj T).toSpecΓ
      (schemeSpaceMap (𝟙 T))
    Nonempty ((Scheme.Modules.structureSheaf ((toScheme B S hS).obj T) ⟶ E⟦i⟧)
      ≃ₗ[Γ((toScheme B S hS).obj T, ⊤)]
        (structureObj (schemeSpace T) ⟶ ((schemeAssociated T).obj E)⟦i⟧)) := by
  let : Linear Γ((toScheme B S hS).obj T, ⊤) ((toScheme B S hS).obj T).Modules :=
    modulesLinear _ (Over.mk ((toScheme B S hS).map (𝟙 T) ≫ ((toScheme B S hS).obj T).toSpecΓ))
  let := modulesLinearOver Γ((toScheme B S hS).obj T, ⊤) ((toScheme B S hS).obj T).toSpecΓ
    (schemeSpaceMap (𝟙 T))
  have : (schemeAssociated T).Linear Γ((toScheme B S hS).obj T, ⊤) :=
    linear_schemeAssociated T _ ((toScheme B S hS).obj T).toSpecΓ (𝟙 T)
  have hO : Stacks.Duality.derivedQuasiCoherent ((toScheme B S hS).obj T)
      (Scheme.Modules.structureSheaf ((toScheme B S hS).obj T)) :=
    Stacks.Duality.DerivedPushforward.derivedCategoryB_singleFunctor_obj _
      (Stacks.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit _)
  have := DerivedCategoryB.derivedCategoryB_isStableUnderShift _
    (Stacks.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre
      ((toScheme B S hS).obj T))
  have hE' : Stacks.Duality.derivedQuasiCoherent ((toScheme B S hS).obj T) (E⟦i⟧) :=
    ObjectProperty.le_shift (P := Stacks.Duality.derivedQuasiCoherent ((toScheme B S hS).obj T))
      i _ hE
  have : (schemeAssociated T).Additive := additive_representedDerivedAssociatedModule B S hS T
  have hb := bijective_representedDerivedAssociatedModule_map B S hS T
    (Scheme.Modules.structureSheaf ((toScheme B S hS).obj T)) (E⟦i⟧) hO hE'
  exact nonempty_linearEquiv_hom_shift Γ((toScheme B S hS).obj T, ⊤) (schemeAssociated T)
    (schemeAssociatedStructureIso T) i hb

end FourierMukai.AlgebraicSpace
