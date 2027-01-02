/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/Monoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Presheaf.MonoidalClosed
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.CategoryTheory.Sites.SheafHom
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.Algebra.Homology.BifunctorShift
public import Mathlib.Algebra.Homology.BifunctorHomotopy
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Preliminaries.Categories.Localization.Monoidal
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# The monoidal structure on sheaves of modules

Let `𝒪` be a sheaf of commutative rings on a site.

## Main definitions

* `DCAG.SheafOfModules.monoidalCategory`: the monoidal structure on sheaves of modules, the
  localization of that on presheaves of modules at the morphisms inverted by sheafification.
* `DCAG.SheafOfModules.symmetricCategory`: its symmetry.
* `DCAG.SheafOfModules.sheafifyTensorIso`: sheafification commutes with tensor products.

## Implementation notes

The structure is defined twice, for the two forms of a sheaf of commutative rings that the library
uses.

## References

* [The Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [The Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
-/

@[expose] public section

universe v u w

section LocalIsomorphisms
open CategoryTheory MonoidalCategory

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The class of morphisms of presheaves of `𝒪`-modules which sheafification inverts: the local
isomorphisms, i.e. the morphisms which are locally injective and locally surjective. -/
abbrev localIso : MorphismProperty (PresheafOfModules.{w}
  (ringPresheaf 𝒪)) :=
  J.W.inverseImage (PresheafOfModules.toPresheaf
    (ringPresheaf 𝒪))

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] in
/-- The local isomorphisms are stable under tensoring on the left. -/
theorem localIso_whiskerLeft
    (X : PresheafOfModules.{w} (ringPresheaf 𝒪))
    {A B : PresheafOfModules.{w} (ringPresheaf
      𝒪)} (f : A ⟶ B)
    (hf : localIso (J := J) 𝒪 f) :
    localIso (J := J) 𝒪 (X ◁ f) :=
  ((localIso (J := J) 𝒪).arrow_mk_iso_iff
      (Arrow.isoMk (β_ X A) (β_ X B) (by simp)) :
    localIso (J := J) 𝒪 (X ◁ f) ↔ localIso (J := J) 𝒪 (f ▷ X)).2
    (DCAG.SheafOfModules.TensorSheafification.W_whiskerRight 𝒪 f X hf)

/-- The class of morphisms inverted by sheafification is a monoidal class of morphisms: it is
multiplicative and stable under whiskering on both sides. -/
instance isMonoidal_localIso : (localIso (J := J) 𝒪).IsMonoidal where
  whiskerLeft X _ _ f hf := localIso_whiskerLeft 𝒪 X f hf
  whiskerRight f hf Y := DCAG.SheafOfModules.TensorSheafification.W_whiskerRight 𝒪 f Y hf

end DCAG.SheafOfModules

end LocalIsomorphisms

section RingSheafSpelling
open CategoryTheory Opposite MonoidalCategory Limits Localization.Monoidal

noncomputable section

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

variable (R : Sheaf J CommRingCat.{w})
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The monoidal category structure on sheaves of modules. -/
@[instance_reducible]
def monoidalCategory :
    MonoidalCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :=
  letI : MonoidalCategory
      (PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj) :=
    PresheafOfModulesOfCommRing.monoidalCategory (R := R.obj)
  Localization.monoidalCategory
    (monoidalLocalIsomorphisms :=
      DCAG.SheafOfModules.isMonoidal_localIso (𝒪 := R.obj))
    (PresheafOfModules.sheafification
      (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
      (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
      (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj))
    (J.W.inverseImage (PresheafOfModules.toPresheaf
      (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)) (Iso.refl _)

attribute [local instance] monoidalCategory

/-- The monoidal structure on sheaves of modules is symmetric. -/
@[instance_reducible]
def symmetricCategory :
    SymmetricCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :=
  letI : MonoidalCategory
      (PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj) :=
    PresheafOfModulesOfCommRing.monoidalCategory (R := R.obj)
  Localization.symmetricCategory
    (monoidalLocalIsomorphisms :=
      DCAG.SheafOfModules.isMonoidal_localIso (𝒪 := R.obj))
    (sourceSymmetric := PresheafOfModulesOfCommRing.symmetricCategory (R := R.obj))
    (PresheafOfModules.sheafification
      (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
      (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
      (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj))
    (J.W.inverseImage (PresheafOfModules.toPresheaf
      (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)) (Iso.refl _)

/-- Module sheafification is a monoidal functor. -/
instance instMonoidalSheafification :
    letI : MonoidalCategory
        (PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj) :=
      PresheafOfModulesOfCommRing.monoidalCategory (R := R.obj)
    (PresheafOfModules.sheafification
      (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
      (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
      (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).Monoidal :=
  letI : MonoidalCategory
      (PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj) :=
    PresheafOfModulesOfCommRing.monoidalCategory (R := R.obj)
  (Localization.coreMonoidal
    (monoidalLocalIsomorphisms :=
      DCAG.SheafOfModules.isMonoidal_localIso (𝒪 := R.obj))
    (PresheafOfModules.sheafification
      (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
      (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
      (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj))
    (J.W.inverseImage (PresheafOfModules.toPresheaf
      (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)) (Iso.refl _)).toMonoidal

end SheafOfModules

namespace DCAG.SheafOfModules.Tensor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{w})
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- `Mod(O)` has a zero object (the zero sheaf of modules): it is preadditive, hence has zero
morphisms, and it has a terminal object. -/
instance hasZeroObject : HasZeroObject (SheafOfModules.{w} (ringSheaf R)) :=
  hasZeroObject_of_hasTerminal_object

end DCAG.SheafOfModules.Tensor
end

end RingSheafSpelling

section StructureSheafSpelling
open CategoryTheory MonoidalCategory Localization

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
  (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- Sheafification of presheaves of modules, with its source spelled over the ring presheaf
`DCAG.ringPresheaf` rather than over
`(DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj`. -/
@[sga "4 IV 12.4" "A-module structure on aM"]
noncomputable abbrev sheafifyFunctor :
    PresheafOfModules.{w} (ringPresheaf 𝒪) ⥤
      SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪) :=
  DCAG.SheafOfModules.TensorSheafification.sheafify 𝒪 h𝒪

/-- Sheafification of presheaves of modules is the localization functor at the local
isomorphisms. -/
instance isLocalization_sheafify :
    (sheafifyFunctor 𝒪 h𝒪).IsLocalization (localIso (J := J) 𝒪) :=
  show ((PresheafOfModules.sheafification.{w}
    (R₀ := (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj)
    (R := DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)
    (𝟙 (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj)).IsLocalization
      (J.W.inverseImage
        (PresheafOfModules.toPresheaf (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
          h𝒪).obj))) from inferInstance

/-- The sheafification of a sheaf of modules is itself: the counit of the sheafification
adjunction is an isomorphism, because sheaves of modules form a reflective subcategory. -/
noncomputable def sheafifyValIso (F : SheafOfModules.{w}
  (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)) :
    (sheafifyFunctor 𝒪 h𝒪).obj F.val ≅ F :=
  (asIso (DCAG.SheafOfModules.TensorSheafification.sheafifyAdjunction 𝒪 h𝒪).counit).app F

/-- The sheafification of the presheaf tensor unit is the tensor unit `SheafOfModules.unit`. -/
noncomputable def sheafifyUnitIso :
    (sheafifyFunctor 𝒪 h𝒪).obj
        (𝟙_ (PresheafOfModules.{w} (ringPresheaf
          𝒪))) ≅
      SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪) :=
  sheafifyValIso 𝒪 h𝒪 (SheafOfModules.unit
    (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))

/-- The monoidal structure on sheaves of `𝒪`-modules, obtained by localizing the monoidal structure
on presheaves of `𝒪`-modules along sheafification. -/
@[instance_reducible]
noncomputable def monoidalCategory :
    MonoidalCategory (SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf
      𝒪 h𝒪)) :=
  Localization.monoidalCategory (sheafifyFunctor 𝒪 h𝒪) (localIso (J := J) 𝒪)
    (sheafifyUnitIso 𝒪 h𝒪)

attribute [local instance] monoidalCategory

/-- Sheafification is compatible with the tensor products: the tensor product of two sheafified
presheaves of modules is the sheafification of their presheaf tensor product. -/
noncomputable def sheafifyTensorIso
    (P Q : PresheafOfModules.{w} (ringPresheaf
      𝒪)) :
    (sheafifyFunctor 𝒪 h𝒪).obj P ⊗ (sheafifyFunctor 𝒪 h𝒪).obj Q ≅
      (sheafifyFunctor 𝒪 h𝒪).obj (P ⊗ Q) :=
  Monoidal.μ (sheafifyFunctor 𝒪 h𝒪) (localIso (J := J) 𝒪) (sheafifyUnitIso 𝒪 h𝒪) P Q

/-- The tensor product of two sheaves of modules is the sheafification of the tensor product of
presheaves of modules.

It is irreducible, since the monoidal structure of `Strict` is formed with it and is otherwise
unfolded wherever two sections of a tensor product are compared. -/
noncomputable irreducible_def tensorObjIso
    (F G : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)) :
    F ⊗ G ≅ ((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).obj F).obj G :=
  ((sheafifyValIso 𝒪 h𝒪 F).symm ⊗ᵢ (sheafifyValIso 𝒪 h𝒪 G).symm) ≪≫
    sheafifyTensorIso 𝒪 h𝒪 F.val G.val ≪≫
      (DCAG.SheafOfModules.Tensor.sheafificationIso
        ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).app _

/-- The braiding on sheaves of modules, transported from the braiding of presheaves of
modules. -/
@[instance_reducible]
noncomputable def braidedCategory :
    BraidedCategory (SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
      h𝒪)) :=
  Localization.braidedCategory (sheafifyFunctor 𝒪 h𝒪) (localIso (J := J) 𝒪)
    (sheafifyUnitIso 𝒪 h𝒪)

/-- The tensor product of sheaves of modules is symmetric. -/
@[instance_reducible]
noncomputable def symmetricCategory :
    letI := braidedCategory 𝒪 h𝒪
    SymmetricCategory (SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf
      𝒪 h𝒪)) :=
  Localization.symmetricCategory (sheafifyFunctor 𝒪 h𝒪) (localIso (J := J) 𝒪)
    (sheafifyUnitIso 𝒪 h𝒪)

end DCAG.SheafOfModules

end StructureSheafSpelling

end
