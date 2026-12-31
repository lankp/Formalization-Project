/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InvertibleDerivedObjects.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Preliminaries.Categories.Monoidal.InvertibleObject
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedMonoidalStructure
public import Preliminaries.CohomologyOfSheaves.InternalHom.MonoidalStructure
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Defs
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.RingSheafProductFactor
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorBoundedAbove
public import Preliminaries.Tags.StacksAttribute
import Preliminaries.Categories.Monoidal.InvertibleObjectDual
import Preliminaries.ModulesOnSites.Sheaf.TrivialRingSheafModules

/-!
# Invertible objects of the derived category of a ringed space

Let $(X, \mathcal O_X)$ be a ringed space and $M$ an object of $D(\mathcal O_X)$.  Stacks 0FPG
compares three conditions on $M$, which are defined here.

## Main definitions

* `DCAG.Cohomology.InvertibleDerived.IsInvertibleObject`: (1) $M$ is invertible for the derived
  tensor product.
* `DCAG.Cohomology.InvertibleDerived.HasInvertibleModuleDecomposition`: (2) there are a locally
  finite decomposition $\mathcal O_X = \prod_n \mathcal O_n$ and invertible $\mathcal O_n$-modules
  $H^n$ with $M \cong \bigoplus_n H^n[-n]$.
* `DCAG.Cohomology.InvertibleDerived.HasLocalInvertibleDegree`: (3) locally on $X$, the object $M$
  is an invertible module in one degree.
* `DCAG.Cohomology.InvertibleDerived.ProductDecomposition`: a locally finite product decomposition
  of $\mathcal O_X$.

## References

* [Stacks Project, Tag 0FPG](https://stacks.math.columbia.edu/tag/0FPG)
* [Stacks Project, Tag 0FFN](https://stacks.math.columbia.edu/tag/0FFN)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open DCAG.SheafOfModules.DerivedMonoidal StrictlyPerfect

universe u d

namespace DCAG.Cohomology.InvertibleDerived

variable (X : RingedSpace.{u, u})

/-- A locally finite product decomposition $\mathcal O_X = \prod_{n \in \mathbb Z} \mathcal O_n$ of
the structure sheaf of a ringed space into sheaves of commutative rings: every point has a
neighbourhood on which all but finitely many $\mathcal O_n$ are zero. -/
structure ProductDecomposition where
  /-- The factors $\mathcal O_n$. -/
  factor : ℤ → Sheaf (Opens.grothendieckTopology X.carrier) CommRingCat.{u}
  /-- The isomorphism of $\mathcal O_X$ with the product of the factors. -/
  iso : X.sheaf ≅ ∏ᶜ factor
  /-- Near every point all but finitely many factors are zero. -/
  locallyFinite : ∀ x : X.carrier, ∃ U : Opens X.carrier, x ∈ U ∧
    {n : ℤ | ¬ Subsingleton ((factor n).obj.obj (op U))}.Finite

namespace ProductDecomposition

variable {X}

/-- The projection $\mathcal O_X \to \mathcal O_n$, as a morphism of sheaves of rings. -/
def proj (D : ProductDecomposition X) (n : ℤ) :
    DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf ⟶
      DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n) :=
  (sheafCompose _ (forget₂ CommRingCat.{u} RingCat.{u})).map (D.iso.hom ≫ Pi.π D.factor n)

/-- Restriction of scalars along $\mathcal O_X \to \mathcal O_n$, from $\mathcal O_n$-modules to
$\mathcal O_X$-modules. It is reducible, so that the instances for `SheafOfModules.restrictScalars`
apply to it. -/
abbrev toOXMod (D : ProductDecomposition X) (n : ℤ) :
    SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n)) ⥤ Mod X.sheaf :=
  SheafOfModules.restrictScalars (D.proj n)

/-- The projection $\mathcal O_X \to \mathcal O_n$ on the site of open subsets of $W$. -/
def projOver (D : ProductDecomposition X) (n : ℤ) (W : Opens X.carrier) :
    (StrictlyPerfect.structureSheafOfRings X).over W ⟶
      (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n)).over W :=
  ((Opens.grothendieckTopology X.carrier).overPullback RingCat.{u} W).map
    (D.proj n)

end ProductDecomposition

variable [inst : HasDerivedCategory.{d} (Mod X.sheaf)]

/-- Condition (2) of Stacks 0FPG: there are a locally finite decomposition
$\mathcal O_X = \prod_n \mathcal O_n$ and invertible $\mathcal O_n$-modules $H^n$ with
$M \cong \bigoplus_n H^n[-n]$ in $D(\mathcal O_X)$. -/
@[stacks 0FPG "condition (2)"]
def HasInvertibleModuleDecomposition (M : DerivedModules X.sheaf) : Prop :=
  letI : HasCoproducts.{u} (DerivedModules X.sheaf) :=
    DCAG.SmallDerivedCategory.hasCoproducts_derivedCategory _
  ∃ (D : ProductDecomposition X)
      (H : ∀ n : ℤ, SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n))),
    (∀ n : ℤ, DCAG.SheafOfModules.Tensor.IsInvertibleModule (D.factor n) (H n)) ∧
      Nonempty (M ≅ ∐ fun n : ℤ ↦
        (DerivedCategory.singleFunctor (Mod X.sheaf) n).obj ((D.toOXMod n).obj (H n)))


variable {X}

omit inst in
omit inst in
/-- If $\mathcal O_n(U) = 0$, then an $\mathcal O_n$-module is zero on every open subset of $U$. -/
theorem isZero_restrict_toOXMod (D : ProductDecomposition X) (n : ℤ)
    (L : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n)))
    {U : Opens X.carrier} (hU : Subsingleton ((D.factor n).obj.obj (op U)))
    {W : Opens X.carrier} (hWU : W ≤ U) :
    IsZero ((X.restrictModules W).obj ((D.toOXMod n).obj L)) := by
  have h1 : Subsingleton
      ((DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n)).obj.obj (op U)) := hU
  exact DCAG.SheafOfModules.isZero_restrictModules_restrictScalars W (D.proj n) L
    (DCAG.SheafOfModules.subsingleton_of_subsingleton_of_le (homOfLE hWU) h1)


/-- Condition (1) of Stacks 0FPG: $M$ is an invertible object of $D(\mathcal O_X)$ for the derived
tensor product. -/
@[stacks 0FPG "condition (1)"]
def IsInvertibleObject (M : DerivedModules X.sheaf) : Prop :=
  letI := DCAG.Cohomology.MonoidalDerived.derivedCategoryMonoidalCategory.{u, d} X
  MonoidalCategory.IsInvertible M

/-- An invertible object of $D(\mathcal O_X)$ has a dual there. -/
theorem exists_exactPairing_of_isInvertibleObject (M : DerivedModules X.sheaf)
    (hM : IsInvertibleObject M) :
    letI := DCAG.Cohomology.MonoidalDerived.derivedCategoryMonoidalCategory.{u, d} X
    ∃ N : DerivedModules X.sheaf, Nonempty (CategoryTheory.ExactPairing M N) :=
  let := DCAG.Cohomology.MonoidalDerived.derivedCategoryMonoidalCategory.{u, d} X
  MonoidalCategory.IsInvertible.exists_exactPairing hM


/-- An $\mathcal O_Y$-module $L$ is invertible: tensoring by $L$ is an equivalence (Stacks 01CS). It
is reducible, being `DCAG.SheafOfModules.IsInvertible` for the structure sheaf of $Y$. -/
abbrev IsInvertibleModule (Y : RingedSpace.{u, u}) (L : StrictlyPerfect.OXMod.{u, u} Y) :
    Prop :=
  DCAG.SheafOfModules.IsInvertible Y.presheaf
    (StrictlyPerfect.structureSheafOfRings Y).property L

omit inst in
/-- There are an open cover $X = \bigcup U_i$, integers $n_i$ and invertible
$\mathcal O_{U_i}$-modules $L_i$ with quasi-isomorphisms $L_i[-n_i] \to E|_{U_i}$. -/
def IsLocallyInvertibleModuleComplex (E : CochainComplex (Mod X.sheaf) ℤ) : Prop :=
  ∃ (I : Type u) (U : I → Opens X.carrier), iSup U = ⊤ ∧
    ∀ i : I, ∃ (n : ℤ) (L : StrictlyPerfect.OXMod.{u, u} (X.restrict (U i).isOpenEmbedding)),
      IsInvertibleModule _ L ∧
      ∃ f : (CochainComplex.singleFunctor _ n).obj L ⟶
          ((X.restrictModules (U i)).mapHomologicalComplex (ComplexShape.up ℤ)).obj E,
        QuasiIso f

/-- Condition (3) of Stacks 0FPG: $M$ is represented by a complex that is, on each member of an open
cover, quasi-isomorphic to an invertible module in one degree. -/
@[stacks 0FPG "condition (3)"]
def HasLocalInvertibleDegree (M : DerivedModules X.sheaf) : Prop :=
  ∃ E : CochainComplex (Mod X.sheaf) ℤ,
    IsLocallyInvertibleModuleComplex E ∧ Nonempty (DerivedCategory.Q.obj E ≅ M)


end DCAG.Cohomology.InvertibleDerived

end
