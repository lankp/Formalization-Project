/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/QuasiCoherent/LocallyFreeSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.SheafBridge
public import SchemeTheory.Divisors.RankLocalGenerators

/-!
# Locally free modules by restriction and by local generators

A module `F` on a scheme `X` can be called finite locally free in two ways: every point has an open
neighbourhood `U` such that `F|_U` is isomorphic to a finite free module
(`AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFree`), or `F` has local generators over a cover
of the site that are bases (`AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree`, [Stacks, Tag
01C6]). The two agree.

## Main definitions

* `DCAG.Modules.restrictIsoFree` and `DCAG.Modules.freeIsoOver`: a trivialization of `F` over the
  localized site `Over U` gives one of `F|_U`, and conversely.
* `DCAG.Modules.localGeneratorsDataOfFreeIsoFamily`: the local generators given by trivializations
  on a cover.

## Main results

* `DCAG.Modules.isFiniteLocallyFree_iff_localGenerators` and
  `DCAG.Modules.isFiniteLocallyFreeOfRank_iff_localGenerators`: the two notions agree.
* `DCAG.Modules.tilde_isFiniteLocallyFreeOfRank_iff_module`: the sheaf associated to an `R`-module
  `M` is finite locally free of rank `r` if and only if `M` is ([Stacks, Tag 05JM]).

## References

* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
* [Stacks Project, Tag 05JM](https://stacks.math.columbia.edu/tag/05JM)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u v u₁

namespace DCAG.Modules

section Site

variable {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [∀ X, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The local generators given by isomorphisms with free sheaves on a cover, whose index types
depend on the member of the cover. -/
noncomputable def localGeneratorsDataOfFreeIsoFamily {M : SheafOfModules.{u} R} {I : Type u₁}
    {A : I → Type u} (Y : I → C) (hY : J.CoversTop Y)
    (h : ∀ i, SheafOfModules.free.{u} (A i) ≅ M.over (Y i)) :
    SheafOfModules.LocalGeneratorsData.{u₁} M where
  I := I
  X := Y
  coversTop := hY
  generators i :=
    (SheafOfModules.free.generatingSections (R := R.over (Y i)) (A i)).ofEpi (h i).hom

/-- A sheaf of modules isomorphic to a finite free sheaf on each member of a cover is finite locally
free. -/
theorem isFiniteLocallyFree_of_free_iso_family {M : SheafOfModules.{u} R} {I : Type u₁}
    {A : I → Type u} (hA : ∀ i, Finite (A i)) (Y : I → C) (hY : J.CoversTop Y)
    (h : ∀ i, SheafOfModules.free.{u} (A i) ≅ M.over (Y i)) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree M :=
  ⟨localGeneratorsDataOfFreeIsoFamily Y hY h,
    ⟨fun i ↦ DCAG.SheafOfModules.isIso_generatingSections_ofEpi (h i)⟩,
    ⟨fun i ↦ ⟨hA i⟩⟩⟩

end Site

section Scheme

variable {X : Scheme.{u}}

/-- The equivalence `AlgebraicGeometry.Scheme.Modules.overEquiv U` carries free sheaves to free
sheaves on the same index type. -/
noncomputable def freeOverEquivIso (U : X.Opens) (I : Type u) :
    SheafOfModules.free (R := (U : Scheme.{u}).ringCatSheaf) I ≅
      (Scheme.Modules.overEquiv U).functor.obj
        (SheafOfModules.free (R := X.ringCatSheaf.over U) I) :=
  letI F := (Scheme.Modules.overEquiv U).functor
  letI h : Limits.PreservesColimitsOfShape.{u, u} (Discrete I) F :=
    Functor.instPreservesColimitsOfShapeOfIsLeftAdjoint.{u, u, u, u + 1, u, u + 1} F
  @SheafOfModules.mapFreeIso _ _ _ _ _ _ _ _ _ _ _ _ F I h (Iso.refl _)

/-- A trivialization of `F` over the localized site `Over U` gives a trivialization of the
restriction of `F` to the open subscheme `U`. -/
noncomputable def restrictIsoFree (U : X.Opens) (F : X.Modules) (I : Type u)
    (e : SheafOfModules.free (R := X.ringCatSheaf.over U) I ≅ F.over U) :
    F.restrict (Scheme.Opens.ι U) ≅ SheafOfModules.free (R := (U : Scheme.{u}).ringCatSheaf) I :=
  (freeOverEquivIso U I ≪≫ (Scheme.Modules.overEquiv U).functor.mapIso e ≪≫
    (Scheme.Modules.overFunctorEquiv U).app F).symm

/-- A trivialization of the restriction of `F` to the open subscheme `U` gives a trivialization of
`F` over the localized site `Over U`. -/
noncomputable def freeIsoOver (U : X.Opens) (F : X.Modules) (I : Type u)
    (e : F.restrict (Scheme.Opens.ι U) ≅
      SheafOfModules.free (R := (U : Scheme.{u}).ringCatSheaf) I) :
    SheafOfModules.free (R := X.ringCatSheaf.over U) I ≅ F.over U :=
  (Scheme.Modules.overEquiv U).functor.preimageIso
    ((freeOverEquivIso U I).symm ≪≫ e.symm ≪≫ ((Scheme.Modules.overFunctorEquiv U).app F).symm)

/-- A family of opens indexed by the points of `X`, each containing its index, covers the final
object of the Zariski site. -/
theorem coversTop_of_mem {U : ↥X → X.Opens} (hU : ∀ x, x ∈ U x) :
    (Opens.grothendieckTopology ↥X).CoversTop U := by
  rw [Opens.coversTop_iff, IsOpenCover, eq_top_iff]
  intro x _
  simp only [Opens.mem_iSup]
  exact ⟨x, hU x⟩

/-- If `F` has local generators that are bases, then every point lies in a member of the cover on
which `F` is free. -/
theorem exists_restrict_iso_free (F : X.Modules)
    (q : SheafOfModules.LocalGeneratorsData.{u} F) (hq : q.IsLocallyFreeData) (x : ↥X) :
    ∃ i : q.I, x ∈ q.X i ∧ Nonempty (F.restrict (Scheme.Opens.ι (q.X i)) ≅
      SheafOfModules.free (R := ((q.X i : Scheme.{u})).ringCatSheaf) (q.generators i).I) := by
  have hc := q.coversTop
  rw [Opens.coversTop_iff] at hc
  have hx : x ∈ ⨆ i, q.X i := by rw [hc]; trivial
  rw [Opens.mem_iSup] at hx
  obtain ⟨i, hi⟩ := hx
  exact ⟨i, hi, ⟨restrictIsoFree (q.X i) F (q.generators i).I
    (@asIso _ _ _ _ (q.generators i).π (hq.isIso i))⟩⟩

/-- A module on a scheme is finite locally free if and only if it has finite local generators that
are bases. -/
theorem isFiniteLocallyFree_iff_localGenerators (F : X.Modules) :
    F.IsFiniteLocallyFree ↔
      AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} F := by
  constructor
  · intro h
    choose U hU I hIfin e using h
    exact isFiniteLocallyFree_of_free_iso_family.{u, u, u} (I := ↥X) hIfin U
      (coversTop_of_mem hU) fun x ↦ freeIsoOver (U x) F (I x) (e x).some
  · rintro ⟨q, hfree, hfin⟩ x
    obtain ⟨i, hi, he⟩ := exists_restrict_iso_free F q hfree x
    exact ⟨q.X i, hi, (q.generators i).I, (hfin.isFiniteType i).finite, he⟩

/-- A module on a scheme is finite locally free of rank `r` if and only if it has local generators
that are bases of `r` elements. -/
theorem isFiniteLocallyFreeOfRank_iff_localGenerators (F : X.Modules) (r : ℕ) :
    F.IsFiniteLocallyFreeOfRank r ↔
      AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} F r := by
  constructor
  · intro h
    choose U hU e using h
    exact DCAG.SheafOfModules.isFiniteLocallyFreeOfRank_of_free_iso.{u, u, u} r U
      (coversTop_of_mem hU) fun x ↦ freeIsoOver (U x) F (ULift.{u} (Fin r)) (e x).some
  · rintro ⟨q, hfree, hr⟩ x
    obtain ⟨i, hi, he⟩ := exists_restrict_iso_free F q hfree x
    refine ⟨q.X i, hi, ⟨he.some ≪≫ ?_⟩⟩
    exact (SheafOfModules.freeFunctor (R := ((q.X i : Scheme.{u})).ringCatSheaf)).mapIso
      ((hr i).some.trans Equiv.ulift.symm).toIso

end Scheme

section Tilde

variable (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]

/-- The sheaf associated to an `R`-module `M` on `Spec R` is finite locally free of rank `r` if and
only if `M` is ([Stacks, Tag 05JM]). -/
@[stacks 05JM "finite locally free of rank r"]
theorem tilde_isFiniteLocallyFreeOfRank_iff_module (r : ℕ) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
        (tilde (R := CommRingCat.of R) (ModuleCat.of R M)) r ↔
      Module.IsFiniteLocallyFreeOfRank R M r :=
  (isFiniteLocallyFreeOfRank_iff_localGenerators _ r).symm.trans
    (_root_.AlgebraicGeometry.isFiniteLocallyFreeOfRank_tilde_iff R M r)

end Tilde

end DCAG.Modules
