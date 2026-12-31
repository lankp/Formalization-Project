/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/DerivedSectionsAmplitude.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; without the declarations that this
library does not need; docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.GlobalSections
public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
public import SchemeTheory.AlgebraicCurves.VanishingResults.DualizingExtension
public import SchemeTheory.CohomologyOfSchemes.QuasicoherentAmplitude

/-!
# The cohomological amplitude of derived global sections

Let $X$ be a proper scheme of dimension at most $d$ over a field $k$.  Derived global sections
$R\Gamma(X, -) \colon D(\mathcal{O}_X) \to D(k)$ raise an upper cohomological bound of an object
with quasi-coherent cohomology by at most $d$.

## Main results

* `AlgebraicGeometry.isZero_derivedCohomology_of_isLE_of_topologicalKrullDim_le`: $H^j(X, K) = 0$
  for $K$ in $D^{\le a}$ with quasi-coherent cohomology and $j > a + d$.

## References

* [Stacks Project, Tag 08D4](https://stacks.math.columbia.edu/tag/08D4)
* [Stacks Project, Tag 02UZ](https://stacks.math.columbia.edu/tag/02UZ)
-/

attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- If $H^n(X, \mathcal{M}) = 0$, then the $n$-th right derived functor of the $A$-module of global
sections vanishes at $\mathcal{M}$. -/
private theorem isZero_rightDerived_globalSectionsOver_obj_of_isZero_hgroup {A : Type u}
    [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) (M : X.Modules) (n : ℕ)
    (h : IsZero (Hgroup X.ringCatSheaf (⊤ : X.Opens) n M)) :
    IsZero (((globalSectionsOver f).rightDerived n).obj M) := by
  have e := (CategoryTheory.Functor.rightDerivedCompIso
    (globalSectionsOver f) (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}) n).symm.app M
  have h' : IsZero (((globalSectionsOver f).rightDerived n ⋙
      forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).obj M) := IsZero.of_iso h e
  exact ModuleCat.isZero_iff_subsingleton.2 (AddCommGrpCat.subsingleton_of_isZero h')

/-- Let $f \colon X \to \operatorname{Spec} k$ be proper with $\dim X \le d$, and let $K$ be an
object of $D(\mathcal{O}_X)$ with quasi-coherent cohomology in degrees $\le a$.  Then $R\Gamma(X,
K)$ lies in degrees $\le a + d$. -/
private theorem isLE_derivedGlobalSectionsOver_obj_of_topologicalKrullDim_le (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] {d : ℕ}
    (hdim : topologicalKrullDim X ≤ (d : WithBot ℕ∞))
    (E : DerivedCategory X.Modules)
    (hcoh : ∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj E).IsQuasicoherent)
    (a : ℤ) (hE : E.IsLE a) :
    ((derivedGlobalSectionsOver f).obj E).IsLE (a + (d : ℤ)) := by
  have h : ((derivedGlobalSectionsOver f).obj E).IsLE (a + ((d + 1 : ℕ) : ℤ) - 1) := by
    refine DCAG.QuasicoherentAmplitude.isLE_obj_of_isZero X (globalSectionsOver f)
      (derivedGlobalSectionsOver f) (derivedGlobalSectionsOverUnit f) (d + 1) (fun M _ p hp ↦ ?_)
      E hcoh a hE
    lift p to ℕ using by lia
    exact (DCAG.DerivedIndexing.isZero_rightDerivedPlus_obj_iff (globalSectionsOver f) rfl M).2
      (isZero_rightDerived_globalSectionsOver_obj_of_isZero_hgroup f M p
        ((isZero_cohomologyOverField_iff_isZero_hgroup k f M p).1
          (isZero_cohomologyOverField_of_topologicalKrullDim_le k f M hdim (by lia))))
  rwa [Nat.cast_succ, ← add_assoc, add_sub_cancel_right] at h

/-- Let $f \colon X \to \operatorname{Spec} k$ be proper with $\dim X \le d$, and let $K$ be an
object of $D(\mathcal{O}_X)$ with quasi-coherent cohomology in degrees $\le a$.  Then $H^j(X, K) =
0$ for $j > a + d$. -/
theorem isZero_derivedCohomology_of_isLE_of_topologicalKrullDim_le (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] {d : ℕ}
    (hdim : topologicalKrullDim X ≤ (d : WithBot ℕ∞))
    (E : DerivedCategory X.Modules)
    (hcoh : ∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj E).IsQuasicoherent)
    (a : ℤ) (hE : E.IsLE a) (j : ℤ) (hj : a + (d : ℤ) < j) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} k) j).obj
      ((derivedGlobalSectionsOver f).obj E)) :=
  have := isLE_derivedGlobalSectionsOver_obj_of_topologicalKrullDim_le k f hdim E hcoh a hE
  DerivedCategory.isZero_of_isLE _ (a + (d : ℤ)) j hj

end AlgebraicGeometry

end
