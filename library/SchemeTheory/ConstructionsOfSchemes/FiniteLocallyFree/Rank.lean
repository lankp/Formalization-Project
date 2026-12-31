/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteLocallyFree/Rank.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyFreeRank
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Local

/-!
# The rank of a finite locally free sheaf and of a finite locally free morphism

Finite local freeness of a fixed rank is invariant under isomorphisms, for sheaves of modules and
for morphisms of schemes. A free sheaf on `r` generators has rank `r`, and an isomorphism of schemes
is finite locally free of rank `1`. On a ringed space with nonzero stalks the rank of a finite
locally free module is a locally constant function ([Stacks, Tag 01C9]).

## Main definitions

* `LocallyFreeRank.locallyFreeRank`: The rank of a locally free sheaf of modules on a ringed space
  with nonzero stalks, as a locally constant function with values in the cardinals.
* `LocallyFreeRank.trivializationOfLocalGenerators`: The trivialisation carried by a member of the
  local-generator data of a locally free sheaf of modules: on `q.X i` the restriction of `F` is
  isomorphic to the free sheaf on the index type of the `i`-th family of generators.

## Main results

* `AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_free_of_equiv`: The free sheaf of
  modules on an index type of cardinality `r` is finite locally free of rank `r`.
* `AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_unit`: The structure sheaf of a
  scheme, viewed as a module over itself, is finite locally free of rank `1`: it is the free module
  on a one-element index type.
* `DCAG.Morphisms.isFiniteLocallyFreeOfRank_one_of_isIso`: An isomorphism of schemes is finite
  locally free of rank `1`.
* `LocallyFreeRank.isLocallyFree_on_openNeighborhoods`: The site-theoretic notion of a locally free
  sheaf of modules provides local trivialisations on open neighbourhoods.
* `LocallyFreeRank.trivialization_rank_eq_locallyFreeRank`: The index set of any local
  trivialisation through a point has cardinality the rank at that point.
* `LocallyFreeRank.locallyFreeRank_eq_mk_generators`: On a member of a local-generator presentation
  of a locally free sheaf of modules, the rank is the cardinality of that member's index set.
* `LocallyFreeRank.scheme_stalksNontrivial`: The structure sheaf of a scheme has nonzero stalks, so
  the rank of a locally free sheaf of modules on a scheme is always defined.

## References

* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
* [Stacks Project, Tag 01C9](https://stacks.math.columbia.edu/tag/01C9)
* [Stacks Project, Tag 02KA](https://stacks.math.columbia.edu/tag/02KA)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The one-element type is equivalent to `Fin 1`. -/
def punitEquivFinOne : PUnit.{u + 1} ≃ Fin 1 where
  toFun _ := 0
  invFun _ := PUnit.unit
  left_inv _ := rfl
  right_inv _ := Subsingleton.elim _ _

/-- The free sheaf of modules on an index type of cardinality `r` is finite locally free of
rank `r`. -/
theorem SheafOfModules.isFiniteLocallyFreeOfRank_free_of_equiv {X : Scheme.{u}} (I : Type u)
    (r : ℕ) (e : I ≃ Fin r) :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (_root_.SheafOfModules.free (R := X.ringCatSheaf) I) r :=
  SheafOfModules.IsFiniteLocallyFreeOfRank.mk.{u, u, u}
    (M := _root_.SheafOfModules.free (R := X.ringCatSheaf) I) (r := r)
    ⟨(_root_.SheafOfModules.free.generatingSections (R := X.ringCatSheaf) I).localGeneratorsData,
      inferInstance, fun _ ↦ ⟨e⟩⟩

/-- The structure sheaf of a scheme, viewed as a module over itself, is finite locally free of
rank `1`: it is the free module on a one-element index type. -/
theorem SheafOfModules.isFiniteLocallyFreeOfRank_unit (X : Scheme.{u}) :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (_root_.SheafOfModules.unit X.ringCatSheaf) 1 :=
  let e : _root_.SheafOfModules.free (R := X.ringCatSheaf) PUnit.{u + 1} ≅
      _root_.SheafOfModules.unit X.ringCatSheaf :=
    Limits.coproductUniqueIso (fun _ : PUnit.{u + 1} ↦ _root_.SheafOfModules.unit X.ringCatSheaf)
  SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso.{u, u, u} e
    (SheafOfModules.isFiniteLocallyFreeOfRank_free_of_equiv PUnit.{u + 1} 1 punitEquivFinOne)

end AlgebraicGeometry

namespace DCAG.Morphisms

/-- An isomorphism of schemes is finite locally free of rank `1`. -/
theorem isFiniteLocallyFreeOfRank_one_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    IsFiniteLocallyFreeOfRank f 1 :=
  .mk (toIsAffineHom := inferInstance)
    (toIsFiniteLocallyFreeOfRank := SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso.{u, u, u}
      (pushforwardStructureSheafIsoUnit (asIso f)).symm
      (SheafOfModules.isFiniteLocallyFreeOfRank_unit Y))

end DCAG.Morphisms

namespace LocallyFreeRank

variable {X : TopCat.{u}} {O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}

/-- The trivialisation carried by a member of the local-generator data of a locally free sheaf
of modules: on `q.X i` the restriction of `F` is isomorphic to the free sheaf on the index type
of the `i`-th family of generators. -/
noncomputable def trivializationOfLocalGenerators
    (F : _root_.SheafOfModules.{u} (toRingSheaf X O))
    (q : _root_.SheafOfModules.LocalGeneratorsData.{u} F) (hq : q.IsLocallyFreeData) (i : q.I) :
    Trivialization X (toRingSheaf X O) F (q.X i) := by
  haveI : IsIso (q.generators i).π := hq.isIso i
  let U := q.X i
  let R := toRingSheaf X O
  let E := U.sheafOfModulesEquivOver R
  refine ⟨(q.generators i).I, ?_⟩
  exact (_root_.SheafOfModules.mapFreeIso E.functor (q.generators i).I
      (U.sheafOfModulesEquivOverUnit R) ≪≫
    E.functor.mapIso (asIso (q.generators i).π) ≪≫
    restrictModIsoOver X U R F).symm

/-- The site-theoretic notion of a locally free sheaf of modules provides local trivialisations
on open neighbourhoods. -/
theorem isLocallyFree_on_openNeighborhoods
    (F : _root_.SheafOfModules.{u} (toRingSheaf X O)) [F.IsLocallyFree] :
    IsLocallyFree X (toRingSheaf X O) F := by
  intro x
  obtain ⟨q, hq⟩ := (inferInstance : F.IsLocallyFree).exists_isLocallyFreeData
  have hxcover : x ∈ ⨆ i, q.X i := by
    rw [(Opens.coversTop_iff X q.X).mp q.coversTop]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hxcover
  exact ⟨q.X i, hi, ⟨trivializationOfLocalGenerators F q hq i⟩⟩

/-- The rank of a locally free sheaf of modules on a ringed space with nonzero stalks, as a locally
constant function with values in the cardinals. -/
@[ega "0 5.4.1", sga "6 I 6.0"]
noncomputable def locallyFreeRank (F : _root_.SheafOfModules.{u} (toRingSheaf X O))
    (hO : StalksNontrivial X O) [F.IsLocallyFree] :
    LocallyConstant X Cardinal.{u} :=
  let h := exists_locallyConstant_rank X O hO F (isLocallyFree_on_openNeighborhoods F)
  ⟨h.choose, h.choose_spec.1⟩

/-- The index set of any local trivialisation through a point has cardinality the rank at that
point. -/
theorem trivialization_rank_eq_locallyFreeRank
    (F : _root_.SheafOfModules.{u} (toRingSheaf X O))
    (hO : StalksNontrivial X O) [F.IsLocallyFree] (x : X) (U : Opens X) (hx : x ∈ U)
    (t : Trivialization X (toRingSheaf X O) F U) :
    t.rank = locallyFreeRank F hO x :=
  (exists_locallyConstant_rank X O hO F
    (isLocallyFree_on_openNeighborhoods F)).choose_spec.2 x U hx t

/-- On a member of a local-generator presentation of a locally free sheaf of modules, the rank
is the cardinality of that member's index set. -/
theorem locallyFreeRank_eq_mk_generators (F : _root_.SheafOfModules.{u} (toRingSheaf X O))
    (hO : StalksNontrivial X O) [F.IsLocallyFree]
    (q : _root_.SheafOfModules.LocalGeneratorsData.{u} F) (hq : q.IsLocallyFreeData) (i : q.I)
    (x : X) (hx : x ∈ q.X i) :
    locallyFreeRank F hO x = Cardinal.mk (q.generators i).I :=
  (trivialization_rank_eq_locallyFreeRank F hO x (q.X i) hx
    (trivializationOfLocalGenerators F q hq i)).symm

/-- The structure sheaf of a scheme has nonzero stalks, so the rank of a locally free sheaf of
modules on a scheme is always defined. -/
theorem scheme_stalksNontrivial (S : Scheme.{u}) : StalksNontrivial S.toTopCat S.sheaf := by
  intro x
  let _ : IsLocalRing (S.presheaf.stalk x) := S.isLocalRing x
  change Nontrivial (S.presheaf.stalk x)
  infer_instance

end LocallyFreeRank
