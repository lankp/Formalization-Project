/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/StalkFreeBridge/StalkFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.LocallyFree
public import Preliminaries.SheavesOfModules.StalkFreeBridge.Comparison
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import SchemeTheory.PropertiesOfSchemes.Stalk

/-!
# Stalks of locally free modules

## Main results

* `DCAG.StalkFreeBridge.nonempty_stalkLinearEquiv`: if `M` is free on `G.I` over `U`, then so are
  its stalks at the points of `U`.
* `DCAG.StalkFreeBridge.nonempty_stalkLinearEquiv_of_isLocallyFreeData`: Let `q` be data that show
  that `M` is locally free. The stalk of `M` at a point of `q.X i` is free on the generators over
  `q.X i`.
* `DCAG.StalkFreeBridge.nonempty_stalkBasis_of_isLocallyFreeData`: Let `q` be data that show that
  `M` is locally free. The stalk of `M` at a point of `q.X i` has a basis on the generators over
  `q.X i`.
* `DCAG.StalkFreeBridge.freeAndFinite_stalk_of_isFiniteLocallyFree`: the stalks of a finite locally
  free module are free of finite rank.
* `DCAG.StalkFreeBridge.finiteLocallyFree_isFiniteLocallyFree`: a module that is finite locally free
  in the sense of `SheafOfModules` is so in the sense of `DCAG.FiniteLocallyFree`.
* `DCAG.StalkFreeBridge.isFiniteLocallyFree_of_finiteLocallyFree`: a module that is finite locally
  free in the sense of `DCAG.FiniteLocallyFree` is so in the sense of `SheafOfModules`.

## References

* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TopologicalSpace

universe w u

namespace DCAG.StalkFreeBridge

variable {X : Scheme.{u}}

/-- Every point lies in a member of an open covering. -/
private theorem exists_mem_of_coversTop {T : Type u} [TopologicalSpace T] {ι : Type w}
    (U : ι → Opens T) (hU : (Opens.grothendieckTopology T).CoversTop U) (x : T) :
    ∃ i, x ∈ U i :=
  ((Opens.coversTop_iff T U).1 hU).exists_mem x

/-- If `M` is free on `G.I` over `U`, then so are its stalks at the points of `U`. -/
theorem nonempty_stalkLinearEquiv (U : X.Opens) (M : X.Modules)
    (G : (M.over U).GeneratingSections) [IsIso G.π] {x : X} (hx : x ∈ U) :
    Nonempty (ToType (TopCat.Presheaf.stalk M.val.presheaf x)
      ≃ₗ[ToType (X.presheaf.stalk x)] (G.I →₀ ToType (X.presheaf.stalk x))) :=
  LocallyFreeRank.Trivialization.stalk_linearEquiv_finsupp (X : TopCat.{u}) X.sheaf M x hx
    (trivializationOfGeneratingSections U M G)

/-- Let `q` be data that show that `M` is locally free.  The stalk of `M` at a point of `q.X i` is
free on the generators over `q.X i`. -/
theorem nonempty_stalkLinearEquiv_of_isLocallyFreeData (M : X.Modules)
    (q : SheafOfModules.LocalGeneratorsData.{w} M) [hq : q.IsLocallyFreeData] (i : q.I)
    {x : X} (hx : x ∈ q.X i) :
    Nonempty (ToType (TopCat.Presheaf.stalk M.val.presheaf x)
      ≃ₗ[ToType (X.presheaf.stalk x)] ((q.generators i).I →₀ ToType (X.presheaf.stalk x))) :=
  have := hq.isIso i
  nonempty_stalkLinearEquiv (q.X i) M (q.generators i) hx

/-- Let `q` be data that show that `M` is locally free.  The stalk of `M` at a point of `q.X i` has
a basis on the generators over `q.X i`. -/
theorem nonempty_stalkBasis_of_isLocallyFreeData (M : X.Modules)
    (q : SheafOfModules.LocalGeneratorsData.{w} M) [q.IsLocallyFreeData] (i : q.I)
    {x : X} (hx : x ∈ q.X i) :
    Nonempty (Module.Basis (q.generators i).I (ToType (X.presheaf.stalk x))
      (ToType (TopCat.Presheaf.stalk M.val.presheaf x))) :=
  (nonempty_stalkLinearEquiv_of_isLocallyFreeData M q i hx).elim
    fun e ↦ ⟨Module.Basis.ofRepr e⟩

/-- The stalks of a finite locally free module are free of finite rank. -/
theorem freeAndFinite_stalk_of_isFiniteLocallyFree (M : X.Modules)
    [hM : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree (R := X.ringCatSheaf) M] (x : X) :
    Module.Free (ToType (X.presheaf.stalk x))
        (ToType (TopCat.Presheaf.stalk M.val.presheaf x)) ∧
      Module.Finite (ToType (X.presheaf.stalk x))
        (ToType (TopCat.Presheaf.stalk M.val.presheaf x)) := by
  obtain ⟨q, hq, hqf⟩ := hM.exists_isFiniteLocallyFreeData
  have := hq
  obtain ⟨i, hi⟩ := exists_mem_of_coversTop q.X q.coversTop x
  obtain ⟨b⟩ := nonempty_stalkBasis_of_isLocallyFreeData M q i hi
  have : Finite (q.generators i).I := (hqf.isFiniteType i).finite
  exact ⟨Module.Free.of_basis b, Module.Finite.of_basis b⟩

/-- A module that is finite locally free in the sense of `SheafOfModules` is so in the sense of
`DCAG.FiniteLocallyFree`. -/
theorem finiteLocallyFree_isFiniteLocallyFree (M : X.Modules)
    [hM : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree (R := X.ringCatSheaf) M] :
    DCAG.FiniteLocallyFree.IsFiniteLocallyFree (R := X.ringCatSheaf) M := by
  constructor
  exact hM.exists_isFiniteLocallyFreeData

/-- A module that is finite locally free in the sense of `DCAG.FiniteLocallyFree` is so in the sense
of `SheafOfModules`. -/
theorem isFiniteLocallyFree_of_finiteLocallyFree (M : X.Modules)
    [hM : DCAG.FiniteLocallyFree.IsFiniteLocallyFree (R := X.ringCatSheaf) M] :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree (R := X.ringCatSheaf) M := by
  constructor
  exact hM.exists_isFiniteLocallyFreeData

end DCAG.StalkFreeBridge

end
