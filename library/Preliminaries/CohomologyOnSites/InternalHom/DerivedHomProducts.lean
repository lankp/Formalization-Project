/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedHomProducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomAdditive
public import Preliminaries.CohomologyOfSheaves.KFlat.Defs
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Limits
import Mathlib.Algebra.Homology.Functor
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
import Mathlib.Topology.Sheaves.Functors
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
import Mathlib.CategoryTheory.Sites.Sheaf
import Preliminaries.Tags.StacksAttribute
import Preliminaries.DividedPowerAlgebra.Crystalline.BigSite.TrivialDividedPowers
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Preliminaries.DividedPowerAlgebra.Ring.Basic
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Sheaves.Init
import Mathlib.CategoryTheory.Limits.ConeCategory
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange
import SchemeTheory.MoreOnMorphisms.Thickenings
import Preliminaries.DividedPowerAlgebra.Extend.Existence
import Mathlib.Algebra.CharP.Algebra
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.DividedPowers.Basic
import Mathlib.RingTheory.DividedPowers.SubDPIdeal
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Ideal.NatInt
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.RingHom.Flat
import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
import Preliminaries.DividedPowerAlgebra.Criteria
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Preliminaries.SitesAndSheaves.CoverLifting
import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Preliminaries.CommutativeAlgebra.DeRham.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Polynomial.Module.TensorProduct
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.Data.Finset.Basic
import Preliminaries.DividedPowerAlgebra.Polynomial.Basic
import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsOnDerivedObjects
import Preliminaries.CohomologyOnSites.InternalHom.KFlatIntoKInjectiveIsKInjective
public import Mathlib.Algebra.Category.ModuleCat.Products

/-!
# Derived internal Hom preserves countable products in its covariant variable

Let `(𝒞, 𝒪)` be a ringed site and `K ∈ D(𝒪)`. This file proves that the functor
`R𝑆heafHom_𝒪(K, -) : D(𝒪) ⥤ D(𝒪)`
(`AlgebraicGeometry.RingedSite.derivedSheafHomBifunctor` evaluated at `K`) preserves the
countable power of an arbitrary object. Together with the additivity and the `𝒪`-linearity of
`library/Preliminaries/CohomologyOnSites/InternalHom/DerivedHomAdditive.lean` this is the
last of the three properties of that functor which carry the derived-completeness condition
`T(-, f) = 0` through derived internal Hom, which is [Stacks, Tag 099A].

## Implementation notes

**The shape of the argument.** Everything is reduced to representatives, exactly as in
`DerivedHomAdditive.lean`: the K-injective resolution is used only to produce objects, never as
a functor, because `DCAG.Injectives.kInjectiveResolutionFunctor` is not additive. Write `K`
as the class of a K-flat complex `A` (`AlgebraicGeometry.RingedSite.kFlatModel`) and the object
`L` whose power is taken as the class of a K-injective complex `B`
(`AlgebraicGeometry.RingedSite.kInjectiveModel`). Then:

* the termwise product `∏ B` of countably many copies of `B` is K-injective, and its class is
  the countable power of `L` in `D(𝒪)` ([Stacks, Tag 0BK6], via
  `DCAG.Injectives.KInjectiveProduct.product_repr_derived`);
* `SheafHom(A, ∏ B)` is the termwise product of the complexes `SheafHom(A, B)`, which is the
  content of `AlgebraicGeometry.RingedSite.isIso_homPiComparison`;
* `SheafHom(A, B)` is K-injective by [Stacks, Tag 0A96], `A` being K-flat and `B` K-injective,
  so the class of `SheafHom(A, ∏ B)` is in turn the countable power of the class of
  `SheafHom(A, B)`;
* and on a K-injective target the derived internal Hom is the class of the internal Hom
  complex, by `AlgebraicGeometry.RingedSite.derivedSheafHomComparison` and its naturality.

So the image of a countable-power fan is a countable-power fan, which is the assertion.

**Why the internal Hom complex commutes with products in the target.** The internal Hom complex
is characterised by its sections: `AlgebraicGeometry.RingedSite.SheafHomComplex.sectionsEquiv`
identifies the degree-`n` sections of `SheafHom(A, M)` over an object `U` with the degree-`n`
cochains from `A|_U` to `M|_U`, and `AlgebraicGeometry.RingedSite.homMap` acts on them by
`AlgebraicGeometry.RingedSite.cochainConj`, that is by composition. The comparison morphism is
therefore an isomorphism as soon as, over every `U` and in every degree, composition with the
projections identifies the cochains into `(∏ B)|_U` with families of cochains into `B|_U`; and
that holds because the value groups of a cochain are morphism groups into `((∏ B).X q)|_U`,
which is a product: products of complexes are formed degreewise
(`CategoryTheory.Limits.PreservesLimit` of `HomologicalComplex.eval`) and restriction to a
slice site preserves them, being a right adjoint
(`SheafOfModules.pullbackPushforwardAdjunction`). That a morphism of sheaves of modules which
is bijective on sections is an isomorphism is the reflection of isomorphisms by
`SheafOfModules.forget` followed by `PresheafOfModules.toPresheaf`, and products of sheaves of
modules are computed on sections because `SheafOfModules.evaluation` preserves limits.

**The quantified `HasMapBifunctor` hypothesis.** The K-flat resolution of [Stacks, Tag 06YS] and
Tag 0A96 are stated under a quantified hypothesis that the total complex of the tensor-product
bifunctor exists. It is not carried here:
`AlgebraicGeometry.RingedSite.hasMapBifunctor_sheafTensor` discharges it for every ringed site
at the diagonal universes, so the results below need no instance binders beyond the ringed site
itself — which is what lets them be used at a slice site without any hypothesis on the slice.

## References

* [Stacks Project, Tag 099A](https://stacks.math.columbia.edu/tag/099A)
* [Stacks Project, Tag 0A96](https://stacks.math.columbia.edu/tag/0A96)
* [Stacks Project, Tag 0BK6](https://stacks.math.columbia.edu/tag/0BK6)
* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex

universe u

namespace AlgebraicGeometry.RingedSite

/-! ### Generalities on product fans -/

/-- A functor which preserves a product carries a product fan to a product fan. -/
def isLimit_fan_map {C D : Type*} [Category C] [Category D] {J : Type} {Y : J → C}
    (F : C ⥤ D) {t : Fan Y} (ht : IsLimit t) [PreservesLimit (Discrete.functor Y) F] :
    IsLimit (Fan.mk (F.obj t.pt) (fun j => F.map (t.proj j))) :=
  Fan.isLimitMapConeEquiv F Y t (isLimitOfPreserves F ht)

/-- **A product fan of modules is a product of the underlying modules.** The projections of a
product fan in `ModuleCat R` identify its apex with the dependent product of the family, so the
map they induce is bijective. -/
theorem bijective_fan_proj {R : Type u} [Ring R] {J : Type} {Y : J → ModuleCat.{u} R}
    {t : Fan Y} (ht : IsLimit t) :
    Function.Bijective (fun (x : t.pt) (j : J) => t.proj j x) := by
  have hprod : IsLimit (Fan.mk (∏ᶜ Y) (Pi.π Y)) := productIsProduct Y
  let f : t.pt ⟶ ModuleCat.of R (∀ j, Y j) :=
    (ht.conePointUniqueUpToIso hprod).hom ≫ (ModuleCat.piIsoPi Y).hom
  have hf (j : J) :
      f ≫ ModuleCat.ofHom (LinearMap.proj j : (∀ i : J, Y i) →ₗ[R] Y j) = t.proj j := by
    rw [Category.assoc, ModuleCat.piIsoPi_hom_ker_subtype]
    exact ht.conePointUniqueUpToIso_hom_comp hprod ⟨j⟩
  convert ConcreteCategory.bijective_of_isIso f using 1
  funext x j
  exact (ConcreteCategory.congr_hom (hf j) x).symm

/-- If `g` and `g ∘ f` are bijective then so is `f`. -/
theorem bijective_of_comp_bijective {α β γ : Type*} {f : α → β} {g : β → γ}
    (hg : Function.Bijective g) (hgf : Function.Bijective (g ∘ f)) : Function.Bijective f :=
  (hg.of_comp_iff' f).mp hgf

/-- **A product fan transported along isomorphisms of its apex and of its family is again a
product fan.** -/
def isLimit_fan_of_iso {C : Type*} [Category C] {J : Type} {Y Y' : J → C}
    {t : Fan Y} (ht : IsLimit t) (P : C) (e : P ≅ t.pt) (eY : ∀ j, Y j ≅ Y' j)
    (p : ∀ j, P ⟶ Y' j) (hp : ∀ j, p j = e.hom ≫ t.proj j ≫ (eY j).hom) :
    IsLimit (Fan.mk P p) := by
  refine Fan.IsLimit.mk _
    (fun s => Fan.IsLimit.lift ht (fun j => s.proj j ≫ (eY j).inv) ≫ e.inv) ?_ ?_
  · intro s j
    rw [Category.assoc, fan_mk_proj, hp j, Iso.inv_hom_id_assoc,
      Fan.IsLimit.fac_assoc ht (fun j => s.proj j ≫ (eY j).inv) j, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  · intro s m hm
    rw [Iso.eq_comp_inv]
    refine Fan.IsLimit.hom_ext ht _ _ fun j => ?_
    rw [Fan.IsLimit.fac ht (fun j => s.proj j ≫ (eY j).inv) j, Category.assoc]
    have hmj : m ≫ e.hom ≫ t.proj j ≫ (eY j).hom = s.proj j := by
      rw [← hp j]
      exact hm j
    rw [← hmj]
    simp

/-- **The localization functor of the derived category preserves products of K-injective
complexes.** This is the limit-cone form of [Stacks, Tag 0BK6]: the termwise product of a family
of K-injective complexes represents the product of the objects they define. -/
def isLimit_fan_Q_pi {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]
    {T : Type} (K : T → CochainComplex A ℤ) [∀ n : ℤ, HasProduct fun t => (K t).X n]
    [HasProduct K] (hK : ∀ t, (K t).IsKInjective) :
    IsLimit (Fan.mk (DerivedCategory.Q.obj (∏ᶜ K))
      (fun t => DerivedCategory.Q.map (Pi.π K t))) := by
  classical
  let c : Fan (fun t => DerivedCategory.Q.obj (K t)) :=
    Fan.mk (DerivedCategory.Q.obj (∏ᶜ K)) (fun t => DerivedCategory.Q.map (Pi.π K t))
  let e (s : Fan (fun t => DerivedCategory.Q.obj (K t))) :=
    DerivedCategory.Q.objObjPreimageIso s.pt
  have hbij (s : Fan (fun t => DerivedCategory.Q.obj (K t))) :=
    DCAG.Injectives.KInjectiveProduct.product_repr_derived K hK
      (DerivedCategory.Q.objPreimage s.pt)
  let lift (s : Fan (fun t => DerivedCategory.Q.obj (K t))) :=
    ((hbij s).surjective (fun t => (e s).hom ≫ s.proj t)).choose
  have fac (s : Fan (fun t => DerivedCategory.Q.obj (K t))) (t : T) :
      lift s ≫ DerivedCategory.Q.map (Pi.π K t) = (e s).hom ≫ s.proj t :=
    congrFun ((hbij s).surjective (fun t => (e s).hom ≫ s.proj t)).choose_spec t
  refine Fan.IsLimit.mk c (fun s => (e s).inv ≫ lift s) (fun s t => ?_) (fun s m hm => ?_)
  · change ((e s).inv ≫ lift s) ≫ DerivedCategory.Q.map (Pi.π K t) = s.proj t
    rw [Category.assoc, fac, Iso.inv_hom_id_assoc]
  · apply (cancel_epi (e s).hom).mp
    simp only [Iso.hom_inv_id_assoc]
    apply (hbij s).injective
    funext t
    change ((e s).hom ≫ m) ≫ DerivedCategory.Q.map (Pi.π K t) =
      lift s ≫ DerivedCategory.Q.map (Pi.π K t)
    rw [Category.assoc, show m ≫ DerivedCategory.Q.map (Pi.π K t) = s.proj t from hm t, fac]

variable (X : RingedSite.{u, u, u})

/-- **The total complex of the tensor product of two complexes of sheaves of modules exists.**
This discharges the quantified hypothesis under which the K-flat resolutions of [Stacks, Tag
06YS] and [Stacks, Tag 0A96] are stated. -/
theorem hasMapBifunctor_sheafTensor
    (K₁ K₂ : CochainComplex (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) ℤ) :
    letI := DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive.{u, u, u, u, u} X.O
    HomologicalComplex.HasMapBifunctor K₁ K₂
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O) (ComplexShape.up ℤ) := by
  let : HasSheafify X.J AddCommGrpCat.{u} := inferInstance
  let : X.J.WEqualsLocallyBijective AddCommGrpCat.{u} := inferInstance
  let := DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive.{u, u, u, u, u} X.O
  unfold HomologicalComplex.HasMapBifunctor
  infer_instance

attribute [local instance] hasMapBifunctor_sheafTensor

/-- Restriction of sheaves of modules to a slice site preserves products: it is a right adjoint,
extension by zero being its left adjoint. -/
instance preservesLimit_overFunctor (U : X.C) {J : Type}
    (Y : J → SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    PreservesLimit (Discrete.functor Y)
      (SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) U) := by
  have : (SheafOfModules.overFunctor.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O) U).IsRightAdjoint :=
    ⟨_, ⟨SheafOfModules.pullbackPushforwardAdjunction
      (F := Over.forget U) (𝟙 ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U) : _ ⟶ _)⟩⟩
  infer_instance

/-- A product of complexes is a product in every degree. -/
def isLimit_fan_eval {J : Type}
    (B : J → CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    [HasProduct B] (q : ℤ) :
    IsLimit (Fan.mk ((∏ᶜ B).X q) (fun j => (Pi.π B j).f q)) :=
  isLimit_fan_map (HomologicalComplex.eval _ _ q) (productIsProduct B)

/-- Products of sheaves of modules are computed on sections. -/
def isLimit_fan_sections {J : Type}
    (Y : J → SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    {t : Fan Y} (ht : IsLimit t) (U : X.C) :
    IsLimit (Fan.mk (t.pt.val.obj (op U)) (fun j => (t.proj j).val.app (op U))) :=
  letI : PreservesLimitsOfShape (Discrete J)
      (SheafOfModules.evaluation.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) (op U)) :=
    SheafOfModules.evaluationPreservesLimitsOfShape.{u}
      (R := (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) (D := Discrete J) (op U)
  isLimit_fan_map
    (SheafOfModules.evaluation.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) (op U)) ht

/-- A composite of morphisms of sheaves of modules acts on sections by composition. -/
theorem sections_comp_apply
    {M N P : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)}
    (φ : M ⟶ N) (ψ : N ⟶ P)
    (V : X.Cᵒᵖ) (y : M.val.obj V) :
    ((φ ≫ ψ).val.app V) y = ψ.val.app V (φ.val.app V y) := rfl

end AlgebraicGeometry.RingedSite

end
