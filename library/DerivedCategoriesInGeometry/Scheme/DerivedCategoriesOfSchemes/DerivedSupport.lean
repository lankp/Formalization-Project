/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedSupport.Defs
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import SchemeTheory.CohomologyOfSchemes.Duality.ExtensionZeroCoherent.DeligneSystemHom
public import SchemeTheory.ConstructionsOfSchemes.DevissageNoetherian.EmptySupportVanishing
public import SchemeTheory.MorphismsOfSchemes.Support.Functoriality

/-!
# The support of an object of the derived category of a scheme

The support $\operatorname{Supp}(E)=\bigcup_j\operatorname{Supp}(\mathcal{H}^j(E))$ of an object
$E$ of $D(X)$, for a scheme $X$ ([Lan26l, §2.2]): its behavior under isomorphisms, shifts and
distinguished triangles, and its value on a module placed in one degree.

## Main results

* `AlgebraicGeometry.Scheme.Modules.derivedSupp_shift`: a shift has the same support.
* `AlgebraicGeometry.Scheme.Modules.derivedSupp_subset_union_of_distinguished`: the support of
  the middle term of a distinguished triangle lies in the union of the supports of the others.
* `AlgebraicGeometry.Scheme.Modules.derivedSupp_singleFunctor_obj`: the support of a module
  placed in degree zero is the support of the module.
* `AlgebraicGeometry.Scheme.Modules.isClosed_derivedSupp`: the support of an object of
  $D^b_{\mathrm{coh}}(X)$ is closed.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, §2.2.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The support of `E` is the union of the supports of the cohomology sheaves of `E`. -/
theorem derivedSupp_eq_iUnion (E : DerivedCategory X.Modules) :
    derivedSupp E =
      ⋃ j : ℤ, SheafOfModules.supp ((DerivedCategory.homologyFunctor X.Modules j).obj E) :=
  rfl

/-- A point lies in the support of `E` if and only if it lies in the support of one of the
cohomology sheaves of `E`. -/
theorem mem_derivedSupp_iff (E : DerivedCategory X.Modules) (x : X) :
    x ∈ derivedSupp E ↔
      ∃ j : ℤ, x ∈ SheafOfModules.supp ((DerivedCategory.homologyFunctor X.Modules j).obj E) := by
  rw [derivedSupp_eq_iUnion, Set.mem_iUnion]

/-- The support of a cohomology sheaf of `E` is contained in the support of `E`. -/
theorem supp_homologyFunctor_obj_subset_derivedSupp (E : DerivedCategory X.Modules) (j : ℤ) :
    SheafOfModules.supp ((DerivedCategory.homologyFunctor X.Modules j).obj E) ⊆ derivedSupp E :=
  fun x hx ↦ (mem_derivedSupp_iff E x).2 ⟨j, hx⟩

/-- The support of `E` is contained in a set if and only if the supports of its cohomology sheaves
are. -/
theorem derivedSupp_subset_iff (E : DerivedCategory X.Modules) (Z : Set X) :
    derivedSupp E ⊆ Z ↔ ∀ j : ℤ,
      SheafOfModules.supp ((DerivedCategory.homologyFunctor X.Modules j).obj E) ⊆ Z := by
  rw [derivedSupp_eq_iUnion, Set.iUnion_subset_iff]

/-- Isomorphic objects of `D(X)` have the same support. -/
theorem derivedSupp_eq_of_iso {E F : DerivedCategory X.Modules} (e : E ≅ F) :
    derivedSupp E = derivedSupp F := by
  rw [derivedSupp_eq_iUnion, derivedSupp_eq_iUnion]
  exact Set.iUnion_congr fun j ↦
    SheafOfModules.supp_eq_of_iso ((DerivedCategory.homologyFunctor X.Modules j).mapIso e)

/-- A zero object of `D(X)` has empty support. -/
theorem derivedSupp_eq_empty_of_isZero {E : DerivedCategory X.Modules} (hE : IsZero E) :
    derivedSupp E = ∅ :=
  Set.subset_empty_iff.1 <| (derivedSupp_subset_iff E ∅).2 fun j ↦
    (SheafOfModules.supp_eq_empty_of_isZero
      ((DerivedCategory.homologyFunctor X.Modules j).map_isZero hE)).subset

/-- The cohomology sheaves of a shift of `E` are those of `E`, with the same supports. -/
theorem supp_homologyFunctor_obj_shift (E : DerivedCategory X.Modules) (n j j' : ℤ)
    (h : n + j = j') :
    SheafOfModules.supp ((DerivedCategory.homologyFunctor X.Modules j).obj (E⟦n⟧)) =
      SheafOfModules.supp ((DerivedCategory.homologyFunctor X.Modules j').obj E) :=
  SheafOfModules.supp_eq_of_iso
    (((DerivedCategory.homologyFunctor X.Modules 0).shiftIso n j j' h).app E)

/-- The support of a shift of `E` is the support of `E`. -/
@[simp]
theorem derivedSupp_shift (E : DerivedCategory X.Modules) (n : ℤ) :
    derivedSupp (E⟦n⟧) = derivedSupp E := by
  refine Set.Subset.antisymm ((derivedSupp_subset_iff _ _).2 fun j ↦ ?_)
    ((derivedSupp_subset_iff _ _).2 fun j ↦ ?_)
  · rw [supp_homologyFunctor_obj_shift E n j (n + j) rfl]
    exact supp_homologyFunctor_obj_subset_derivedSupp E (n + j)
  · rw [← supp_homologyFunctor_obj_shift E n (j - n) j (by lia)]
    exact supp_homologyFunctor_obj_subset_derivedSupp (E⟦n⟧) (j - n)

/-- The support of the middle term of a distinguished triangle of `D(X)` is contained in the
union of the supports of the two other terms. -/
theorem derivedSupp_subset_union_of_distinguished
    (T : Pretriangulated.Triangle (DerivedCategory X.Modules))
    (hT : T ∈ Pretriangulated.distinguishedTriangles) :
    derivedSupp T.obj₂ ⊆ derivedSupp T.obj₁ ∪ derivedSupp T.obj₃ :=
  (derivedSupp_subset_iff _ _).2 fun j ↦
    (SheafOfModules.supp_subset_union_of_exact _
      (DerivedCategory.HomologySequence.exact₂ T hT j)).trans
      (Set.union_subset_union (supp_homologyFunctor_obj_subset_derivedSupp T.obj₁ j)
        (supp_homologyFunctor_obj_subset_derivedSupp T.obj₃ j))

/-- The support of a module placed in degree zero is the support of the module. -/
@[simp]
theorem derivedSupp_singleFunctor_obj (F : X.Modules) :
    derivedSupp ((DerivedCategory.singleFunctor X.Modules 0).obj F) = SheafOfModules.supp F := by
  have h₀ : SheafOfModules.supp ((DerivedCategory.homologyFunctor X.Modules 0).obj
      ((DerivedCategory.singleFunctor X.Modules 0).obj F)) = SheafOfModules.supp F :=
    SheafOfModules.supp_eq_of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso X.Modules 0).app F)
  refine Set.Subset.antisymm ((derivedSupp_subset_iff _ _).2 fun j ↦ ?_)
    (h₀.superset.trans (supp_homologyFunctor_obj_subset_derivedSupp _ 0))
  have hz (h : IsZero ((DerivedCategory.homologyFunctor X.Modules j).obj
      ((DerivedCategory.singleFunctor X.Modules 0).obj F))) :
      SheafOfModules.supp ((DerivedCategory.homologyFunctor X.Modules j).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj F)) ⊆ SheafOfModules.supp F :=
    (SheafOfModules.supp_eq_empty_of_isZero h).subset.trans (Set.empty_subset _)
  rcases lt_trichotomy j 0 with h | rfl | h
  · exact hz (DerivedCategory.isZero_of_isGE _ 0 j h)
  · exact h₀.subset
  · exact hz (DerivedCategory.isZero_of_isLE _ 0 j h)

/-- An object of $D(X)$ is zero if and only if its support is empty. -/
theorem isZero_iff_derivedSupp_eq_empty (E : DerivedCategory X.Modules) :
    IsZero E ↔ derivedSupp E = ∅ := by
  rw [DerivedCategory.isZero_iff_forall_isZero_homology, derivedSupp_eq_iUnion,
    Set.iUnion_eq_empty]
  exact forall_congr' fun j ↦ ⟨SheafOfModules.supp_eq_empty_of_isZero,
    SheafOfModules.isZero_of_supp_eq_empty _⟩

/-- The support of an object of $D^b_{\mathrm{coh}}(X)$ is closed: it is a finite union of
supports of coherent modules, which are closed (Stacks, Tag 056J).

[Lan26l, proof of Proposition 5.3]: "Recall that $\operatorname{Supp}(E)$ is closed. Indeed, it
is a finite union of supports of coherent modules." -/
theorem isClosed_derivedSupp {E : DerivedCategory X.Modules} (hE : boundedCoherentDerived X E) :
    IsClosed (derivedSupp E) := by
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hcoh⟩ := hE
  have h : derivedSupp E = ⋃ j ∈ Finset.Icc a b,
      SheafOfModules.supp ((DerivedCategory.homologyFunctor X.Modules j).obj E) := by
    refine Set.Subset.antisymm ((derivedSupp_subset_iff _ _).2 fun j x hx ↦ ?_)
      (Set.iUnion₂_subset fun j _ ↦ supp_homologyFunctor_obj_subset_derivedSupp E j)
    have hj : j ∈ Finset.Icc a b := by
      by_contra hj
      have hz : IsZero ((DerivedCategory.homologyFunctor X.Modules j).obj E) := by
        rcases lt_or_ge j a with h | h
        · exact ha j h
        · exact hb j (by simp only [Finset.mem_Icc, not_and, not_le] at hj; exact hj h)
      rw [SheafOfModules.supp_eq_empty_of_isZero hz] at hx
      exact Set.notMem_empty x hx
    exact Set.mem_biUnion hj hx
  rw [h]
  exact isClosed_biUnion_finset fun j _ ↦
    have := (hcoh j).isFiniteType
    SheafOfModules.isClosed_supp _

end AlgebraicGeometry.Scheme.Modules
