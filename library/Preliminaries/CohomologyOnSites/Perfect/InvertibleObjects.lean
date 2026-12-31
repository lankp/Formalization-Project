/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/InvertibleObjects.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.GradedObject.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Preliminaries.Categories.Monoidal.Rigid
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOnSites.DerivedTensor.OnARingedSite
public import Preliminaries.CohomologyOnSites.Monoidal.ComplexesOfModules
public import Preliminaries.CohomologyOnSites.Monoidal.DerivedCategory
public import Preliminaries.CohomologyOnSites.Perfect.PerfectObjects
public import Preliminaries.CohomologyOnSites.Slice.RestrictionOfComplexes
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.Functoriality
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.CoproductSheafification
public import Preliminaries.ModulesOnSites.Sheaf.FiniteTypeKernel
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleSummandNoSliceSheafify
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleSummandSheafify
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalStrictColimits
public import Preliminaries.ModulesOnSites.Sheaf.RingSheafProductFactor
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionMonoidal
public import Preliminaries.ModulesOnSites.Sheaf.TensorAssociatorSections
public import Preliminaries.ModulesOnSites.Sheaf.TrivialRingSheafModules
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ZeroDifferentialCoproduct
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LeftDualLocalDualBasis
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
import Preliminaries.Tags.StacksAttribute

/-!
# Invertible objects of the derived category of a ringed site

Let `(C, O)` be a ringed site. An object of `D(O)` which is the direct sum `⨁ ℋ^n[-n]` of
invertible modules over the factors of a locally finite direct product decomposition
`O = ∏_{n ∈ ℤ} O_n` of the structure sheaf is a perfect object of `D(O)`.

## Main definitions

* `AlgebraicGeometry.RingedSite.InvertibleDerived.ProductDecomposition`: a locally finite direct
  product decomposition `O = ∏_{n ∈ ℤ} O_n` of the structure sheaf of a ringed site.
* `AlgebraicGeometry.RingedSite.InvertibleDerived.HasInvertibleModuleDecomposition`: that such a
  decomposition exists together with invertible `O_n`-modules `ℋ^n` and an identification
  `M = ⨁ ℋ^n[-n]` in `D(O)`.

## Implementation notes

A direct product decomposition is carried by
`DCAG.SheafOfModules.RingSheafProductFactor.ProductPresentation`, the family of projections
`O ⟶ O_n` whose joint evaluation on the sections over every object of the site is bijective;
this says `O = ∏ O_n` without asking the category of sheaves of commutative rings for
`ℤ`-indexed products. Local finiteness is read on the rings of sections: `O_n|_V` is the zero
sheaf exactly when `O_n(V)` is the zero ring, since a ring map out of the zero ring forces its
target to be zero.

The direct sum `⨁ ℋ^n[-n]` is spelled as the object represented by the complex with `ℋ^n` in
degree `n` and zero differentials. `CochainComplex.derivedCoproductIso` identifies it with the
coproduct `∐ ℋ^n[-n]` whenever the derived category has `ℤ`-indexed coproducts, so no such
coproduct is required to state the hypothesis or to run the argument.

Above an object `V` of the site only finitely many factors survive, each `ℋ^n` is locally a
direct summand of a finite free `O_n`-module and `O_n` is a direct summand of `O`,
so the representing complex is, on a covering of every object, strictly perfect. The covering is
assembled as the sieve of those arrows whose source carries the required local structure: that
set of arrows is a sieve because restriction along an arrow of the site preserves both
vanishing and the property of being a direct summand of a finite free module.

## References

* [Stacks Project, Tag 0FPY](https://stacks.math.columbia.edu/tag/0FPY)
* [Stacks Project, Tag 0B8N](https://stacks.math.columbia.edu/tag/0B8N)
* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.SheafOfModules.DerivedMonoidal

universe u v w d

namespace AlgebraicGeometry.RingedSite.InvertibleDerived

/-! ### Transport of strict perfectness along an isomorphism -/

section Transport

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{w})
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Strict perfectness transported along an isomorphism of complexes.

The universes of the objects, of the morphisms and of the sections of the structure sheaf are
independent, as they are for `AlgebraicGeometry.RingedSite.IsPerfectComplex`: neither condition
of strict perfectness refers to the size of the site. -/
theorem isStrictlyPerfect_of_iso {P Q : CochainComplex (SheafOfModules.{w} R) ℤ} (e : P ≅ Q)
    (hP : IsStrictlyPerfect R P) : IsStrictlyPerfect R Q where
  bounded := hP.bounded.subset fun i hi hz =>
    hi (((HomologicalComplex.eval _ _ i).mapIso e).isZero_iff.mp hz)
  termDirectSummand i :=
    IsDirectSummandOfFiniteFree.of_iso R ((HomologicalComplex.eval _ _ i).mapIso e).symm
      (hP.termDirectSummand i)

end Transport

/-! ### Finite free modules as finite direct sums of copies of the structure sheaf -/

section FiniteFree

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Sheaves of `O`-modules have finite direct sums: they form an abelian category, hence have
finite products, and a preadditive category with finite products has finite biproducts. -/
local instance hasFiniteBiproducts_sheafOfModules :
    HasFiniteBiproducts (SheafOfModules.{u} R) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- The free module on `n` generators is the direct sum of `n` copies of the structure sheaf. -/
def freeIsoBiproductFin (n : ℕ) :
    SheafOfModules.free (R := R) (ULift.{u} (Fin n)) ≅
      ⨁ (fun _ : Fin n => SheafOfModules.unit R) :=
  Sigma.whiskerEquiv (f := fun _ : ULift.{u} (Fin n) => SheafOfModules.unit R)
      (g := fun _ : Fin n => SheafOfModules.unit R) Equiv.ulift (fun _ => Iso.refl _) ≪≫
    (biproduct.isoCoproduct (fun _ : Fin n => SheafOfModules.unit R)).symm

/-- A retract of a finite direct sum of copies of the structure sheaf is a direct summand of a
finite free module. -/
theorem isDirectSummandOfFiniteFree_of_retract_biproduct {F : SheafOfModules.{u} R} {n : ℕ}
    (ret : Retract F (⨁ (fun _ : Fin n => SheafOfModules.unit R))) :
    IsDirectSummandOfFiniteFree R F := by
  have r := ret.trans (freeIsoBiproductFin R n).symm.retract
  exact (isDirectSummandOfFiniteFree_iff_free R F).mpr ⟨n, r.i, r.r, r.retract⟩

/-- A family of retracts gives a retract of the direct sums. -/
def retractBiproduct {A : Type*} [Category* A] [Preadditive A] {ι : Type*} {f g : ι → A}
    [HasBiproduct f] [HasBiproduct g] (ρ : ∀ j, Retract (f j) (g j)) : Retract (⨁ f) (⨁ g) where
  i := biproduct.map fun j => (ρ j).i
  r := biproduct.map fun j => (ρ j).r
  retract := biproduct.hom_ext _ _ fun j => by simp [(ρ j).retract]

end FiniteFree

/-! ### Locally finite direct product decompositions of the structure sheaf -/

section Decomposition

variable (X : RingedSite.{u, u, u})

/-- A **locally finite direct product decomposition** `O = ∏_{n ∈ ℤ} O_n` of the structure sheaf
of a ringed site: a family of sheaves of commutative rings indexed by the integers, a
presentation of `O` as their product, and the condition that every object of the site has a
covering on whose members all but finitely many factors are the zero ring. -/
structure ProductDecomposition where
  /-- The factors `O_n` of the decomposition. -/
  factor : ℤ → Sheaf X.J CommRingCat.{u}
  /-- The presentation of the structure sheaf as the product of the factors. -/
  presentation : DCAG.SheafOfModules.RingSheafProductFactor.ProductPresentation X.O factor
  /-- Local finiteness: every object has a covering on whose members only finitely many factors
  are nonzero. -/
  locallyFinite : ∀ U : X.C, ∃ S : Presieve U, Sieve.generate S ∈ X.J U ∧
    ∀ ⦃V : X.C⦄ (f : V ⟶ U), S f →
      {n : ℤ | ¬ Subsingleton ((factor n).obj.obj (op V))}.Finite

namespace ProductDecomposition

variable {X}

/-- The projection `O ⟶ O_n` onto the `n`-th factor, as a morphism of the sheaves of (not
necessarily commutative) rings over which modules are taken. -/
def proj (D : ProductDecomposition X) (n : ℤ) :
    DCAG.SheafOfModules.Tensor.ringSheaf X.O ⟶
      DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n) :=
  (sheafCompose _ (forget₂ CommRingCat.{u} RingCat.{u})).map (D.presentation.π n)

/-- An `O_n`-module viewed as an `O`-module, by restriction of scalars along the projection onto
the `n`-th factor. -/
abbrev toOMod (D : ProductDecomposition X) (n : ℤ) :
    SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n)) ⥤
      SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) :=
  SheafOfModules.restrictScalars (D.proj n)

/-- Each factor `O_n`, viewed as an `O`-module, is a direct summand of `O`: the projection onto
the factor is split by the inclusion of the factor into the product. -/
theorem nonempty_retract_toOMod_unit (D : ProductDecomposition X) (n : ℤ) :
    Nonempty (Retract ((D.toOMod n).obj
        (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n))))
      (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))) :=
  DCAG.SheafOfModules.RingSheafProductFactor.nonempty_retract D.presentation n

/-- The projection `O ⟶ O_n` of the sheaves of rings of the slice sites over an object. -/
def projOver (D : ProductDecomposition X) (n : ℤ) (V : X.C) :
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V ⟶
      (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n)).over V :=
  (X.J.overPullback RingCat.{u} V).map (D.proj n)

/-- An `O_n`-module on the slice site over `V`, viewed as an `O|_V`-module. -/
abbrev toOModOver (D : ProductDecomposition X) (n : ℤ) (V : X.C) :
    SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n)).over V) ⥤
      SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V) :=
  SheafOfModules.restrictScalars (D.projOver n V)

/-- A factor which is the zero ring over an object contributes nothing there: a module over it,
viewed as an `O`-module and restricted to the slice site, is a zero object. -/
theorem isZero_over_toOMod (D : ProductDecomposition X) (n : ℤ)
    (L : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n)))
    {V : X.C} (hV : Subsingleton ((D.factor n).obj.obj (op V))) :
    IsZero ((SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) V).obj
      ((D.toOMod n).obj L)) := by
  refine DCAG.SheafOfModules.isZero_of_forall_subsingleton_sections _ fun W => ?_
  exact DCAG.SheafOfModules.subsingleton_sections L
    (DCAG.SheafOfModules.subsingleton_of_subsingleton_of_le (W.unop).hom hV)

/-- The sieve of arrows over whose source only finitely many factors of the decomposition are
nonzero. -/
def finiteSupportSieve (D : ProductDecomposition X) (U : X.C) : Sieve U where
  arrows V _ := {n : ℤ | ¬ Subsingleton ((D.factor n).obj.obj (op V))}.Finite
  downward_closed hf g := hf.subset fun n hn hsub => hn
    (DCAG.SheafOfModules.subsingleton_of_subsingleton_of_le
      (T := DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n)) g hsub)

/-- The sieve of local finiteness is a covering sieve of every object. -/
theorem finiteSupportSieve_mem (D : ProductDecomposition X) (U : X.C) :
    D.finiteSupportSieve U ∈ X.J U := by
  obtain ⟨S, hS, hfin⟩ := D.locallyFinite U
  refine X.J.superset_covering ?_ hS
  rintro W g ⟨Z, a, b, hb, rfl⟩
  exact (D.finiteSupportSieve U).downward_closed (hfin b hb) a

end ProductDecomposition

end Decomposition

/-! ### Decompositions into shifted invertible modules -/

section Clause

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{d} (Mod X.O)]

/-- **A decomposition into shifted invertible modules** ([Stacks, Tag 0FPY], (2)): there is a
locally finite direct product decomposition `O = ∏_{n ∈ ℤ} O_n` of the structure sheaf and for each
`n` an invertible `O_n`-module `ℋ^n` such that `M = ⨁_{n ∈ ℤ} ℋ^n[-n]` in `D(O)`, the direct sum
being the object represented by the complex carrying `ℋ^n`, viewed as an `O`-module, in degree `n`
with zero differentials. -/
def HasInvertibleModuleDecomposition (M : DerivedModules X.O) : Prop :=
  ∃ (D : ProductDecomposition X)
      (H : ∀ n : ℤ, SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n))),
    (∀ n : ℤ, DCAG.SheafOfModules.Tensor.IsInvertibleModule (D.factor n) (H n)) ∧
      Nonempty (M ≅ DerivedCategory.Q.obj
        (CochainComplex.zeroDifferentialComplex fun n => (D.toOMod n).obj (H n)))

/-- The complex with the module `ℋ^n` in degree `n` and zero differentials is the direct sum
`∐ ℋ^n[-n]` in `D(O)`, whenever that coproduct exists there. -/
theorem iso_coproduct_zeroDifferentialComplex
    [PreservesColimitsOfShape (Discrete ℤ) (DerivedCategory.Q (C := Mod X.O))]
    (D : ProductDecomposition X)
    (H : ∀ n : ℤ, SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n)))
    [HasCoproduct fun n : ℤ =>
      (DerivedCategory.singleFunctor (Mod X.O) n).obj ((D.toOMod n).obj (H n))] :
    Nonempty ((∐ fun n : ℤ =>
        (DerivedCategory.singleFunctor (Mod X.O) n).obj ((D.toOMod n).obj (H n))) ≅
      DerivedCategory.Q.obj
        (CochainComplex.zeroDifferentialComplex fun n => (D.toOMod n).obj (H n))) :=
  ⟨CochainComplex.derivedCoproductIso fun n : ℤ => (D.toOMod n).obj (H n)⟩

end Clause

/-! ### Perfectness -/

section Perfect

variable {X : RingedSite.{u, v, w}}
  [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{w}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The category of sheaves of modules over the restriction of a sheaf of rings to an object of
the site has finite biproducts. -/
local instance hasFiniteBiproductsOver (R : Sheaf X.J RingCat.{w}) (V : X.C) :
    HasFiniteBiproducts (SheafOfModules.{w} (R.over V)) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- Restriction of sheaves of `O`-modules along an arrow of the site preserves finite colimits. -/
local instance preservesFiniteColimitsOverMap {V W : X.C} (g : W ⟶ V) :
    PreservesFiniteColimits
      (SheafOfModules.overMap.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) g) :=
  DCAG.SheafOfModules.LocalCokernel.overMap_preservesFiniteColimits g

/-- Restriction along an arrow of the site carries the restriction of a complex of `O`-modules
to the restriction of the same complex further down. -/
def restrictComplexOverIso {V W : X.C} (g : W ⟶ V)
    (E : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    ((SheafOfModules.overMap.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
        g).mapHomologicalComplex (ComplexShape.up ℤ)).obj (X.restrictComplex E V) ≅
      X.restrictComplex E W :=
  (Functor.mapHomologicalComplexCompIso
    (SheafOfModules.overFunctorMap.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) g)
    (ComplexShape.up ℤ)).app E

/-- Being a direct summand of a finite free module passes from the restriction of an `O`-module
to an object of the site to its restriction along any arrow into that object. -/
theorem isDirectSummandOfFiniteFree_over {V W : X.C} (g : W ⟶ V)
    {M : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)}
    (hM : IsDirectSummandOfFiniteFree ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V)
      ((SheafOfModules.overFunctor.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) V).obj M)) :
    IsDirectSummandOfFiniteFree ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over W)
      ((SheafOfModules.overFunctor.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) W).obj M) :=
  IsDirectSummandOfFiniteFree.of_iso _
    (((SheafOfModules.overFunctorMap.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) g).app
      M).symm)
    (SheafOfModules.isDirectSummandOfFiniteFree_map
      (SheafOfModules.overMap.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) g)
      (SheafOfModules.overMapUnitIso g) _ hM)

/-- Strict perfectness of the restriction of a complex of `O`-modules passes to the restriction
along any arrow of the site. -/
theorem isStrictlyPerfect_restrictComplex {V W : X.C} (g : W ⟶ V)
    {E : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (hE : IsStrictlyPerfect ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V)
      (X.restrictComplex E V)) :
    IsStrictlyPerfect ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over W)
      (X.restrictComplex E W) :=
  isStrictlyPerfect_of_iso _ (restrictComplexOverIso g E)
    (SheafOfModules.isStrictlyPerfect_map
      (SheafOfModules.overMap.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) g)
      (SheafOfModules.overMapUnitIso g) hE)

/-- The sieve of arrows over whose source the restriction of a complex of `O`-modules is strictly
perfect. -/
def strictlyPerfectSieve
    (E : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (U : X.C) :
    Sieve U where
  arrows W _ := IsStrictlyPerfect ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over W)
    (X.restrictComplex E W)
  downward_closed hf g := isStrictlyPerfect_restrictComplex g hf

/-- A complex of `O`-modules whose restriction is strictly perfect on a covering of every object
is a perfect complex. -/
theorem isPerfectComplex_of_strictlyPerfectSieve
    (E : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (h : ∀ U : X.C, strictlyPerfectSieve E U ∈ X.J U) :
    X.IsPerfectComplex E := by
  intro U
  refine ⟨(strictlyPerfectSieve E U).arrows, ?_,
    fun V f hf => ⟨X.restrictComplex E V, hf, 𝟙 _, inferInstance⟩⟩
  rw [Sieve.generate_sieve]
  exact h U

variable {X : RingedSite.{u, u, u}}
  [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-! ### The local structure of a factor module -/

section Summand

/-- **The transport step.** If an `O_n`-module `ℒ` is, over an object `V` of the site, a split
subobject of a finite product of copies of `O_n`, and if `O_n` is a direct summand of `O` as an
`O`-module, then `ℒ` viewed as an `O`-module restricts to a direct summand of a finite free
`O|_V`-module. -/
theorem isDirectSummandOfFiniteFree_over_toOMod (D : ProductDecomposition X) (n : ℤ)
    (L : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n)))
    (ret : Retract ((D.toOMod n).obj
        (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n))))
      (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    (V : X.C) (k : ℕ)
    (s : L.over V ⟶ ∏ᶜ fun _ : Fin k =>
      SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n)).over V))
    (hs : IsSplitMono s) :
    IsDirectSummandOfFiniteFree ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V)
      ((SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) V).obj
        ((D.toOMod n).obj L)) := by
  have := hs
  have ρ₀ : Retract (L.over V) (⨁ fun _ : Fin k =>
      SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n)).over V)) :=
    (⟨s, retraction s, IsSplitMono.id s⟩ : Retract (L.over V) (∏ᶜ _)).trans
      (Retract.ofIso (biproduct.isoProduct _).symm)
  have ρᵤ : Retract ((D.toOModOver n V).obj (SheafOfModules.unit
        ((DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n)).over V)))
      (SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V)) :=
    ret.map (SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) V)
  have ρ : Retract ((D.toOModOver n V).obj (L.over V))
      (⨁ fun _ : Fin k =>
        SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V)) :=
    (ρ₀.map (D.toOModOver n V)).trans
      ((Retract.ofIso ((D.toOModOver n V).mapBiproduct _)).trans
        (retractBiproduct fun _ : Fin k => ρᵤ))
  exact isDirectSummandOfFiniteFree_of_retract_biproduct _ ρ

/-- The sieve of arrows over whose source a factor module, viewed as an `O`-module, is a direct
summand of a finite free `O`-module. -/
def summandSieve (D : ProductDecomposition X) (n : ℤ)
    (L : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n))) (U : X.C) :
    Sieve U where
  arrows W _ := IsDirectSummandOfFiniteFree ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over W)
    ((SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) W).obj
      ((D.toOMod n).obj L))
  downward_closed hf g := isDirectSummandOfFiniteFree_over g hf

/-- **An invertible module over a factor of a product decomposition is locally a direct summand of a
finite free module.** An invertible `O_n`-module, viewed as an `O`-module, is a direct summand of a
finite free `O`-module on a covering of every object of the site. -/
theorem summandSieve_mem (D : ProductDecomposition X) (n : ℤ)
    (L : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n)))
    (hL : DCAG.SheafOfModules.Tensor.IsInvertibleModule (D.factor n) L) (U : X.C) :
    summandSieve D n L U ∈ X.J U := by
  obtain ⟨ret⟩ := D.nonempty_retract_toOMod_unit n
  obtain ⟨I, V, f, hcov, hsplit⟩ :=
    @DCAG.SheafOfModules.exists_cover_isDirectSummand_finiteFree
      _ _ _ _ _ _ (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n)).property L hL U
  refine X.J.superset_covering ?_ hcov
  rintro W g ⟨Z, a, b, hb, rfl⟩
  cases hb with
  | mk i =>
    obtain ⟨k, t, ht⟩ := hsplit i
    exact (summandSieve D n L U).downward_closed
      (isDirectSummandOfFiniteFree_over_toOMod D n L ret (V i) k t ht) a

end Summand

end Perfect

end AlgebraicGeometry.RingedSite.InvertibleDerived

end
