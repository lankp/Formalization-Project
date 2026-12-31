/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/Locality/CohomologyVanishesLocally.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.ModulesOnSites.Sheaf.ToSheafFiniteColimits
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Cohomology of sheaves of modules over open subsets

A ringed space is a space `X` with a sheaf of rings `R : Sheaf (Opens.grothendieckTopology X)
RingCat`; its modules are `SheafOfModules R`.

## Main definitions

* `secF R U`: the functor `Γ(U, -)` of sections over `U`, with values in abelian groups.
* `Hfunctor R U n`, `Hgroup R U n F`: the cohomology `Hⁿ(U, -)`, the right derived functors of
  `secF R U`.
* `Hrestrict R h n F`: the restriction map `Hⁿ(V, F) ⟶ Hⁿ(U, F)` for `U ≤ V`.

## Main results

* `exists_opens_cover_of_mem_grothendieckTopology`: a covering sieve of an open subset contains an
  open cover.

## References

* [Stacks Project, Tag 01E3](https://stacks.math.columbia.edu/tag/01E3)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u

section

variable {X : Type u} [TopologicalSpace X]
variable (R : Sheaf (Opens.grothendieckTopology X) RingCat)
variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat]
variable [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat]
variable [EnoughInjectives (SheafOfModules R)]

/-- The global-sections-over-`U` functor evaluated on abelian-group sheaves is additive. -/
instance secAdditive (U : Opens X) :
    ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat).obj (op U)).Additive :=
  inferInstanceAs (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat
    ⋙ (evaluation (Opens X)ᵒᵖ AddCommGrpCat).obj (op U)).Additive

/-- The functor `Γ(U, -)` from sheaves of modules to abelian groups: the forgetful functor to
abelian sheaves, then sections over `U`. -/
@[ega "0 12.1.1" "partial", sga "4½ Arcata 1.6.5" "special case"]
noncomputable abbrev secF (U : Opens X) : SheafOfModules R ⥤ AddCommGrpCat :=
  SheafOfModules.toSheaf R ⋙ (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat).obj (op U)

/-- The global-sections functor `secF R U` is additive. -/
instance secFAdditive (U : Opens X) : (secF R U).Additive :=
  Functor.instAdditiveComp _ _

/-- The cohomology functor `Hⁿ(U, -)` of sheaves of modules: the `n`-th right derived functor of
`Γ(U, -)`. -/
@[ega "0 12.1.1", sga "4 V 2.4.1" "special case", sga "4½ Cycle 1.1.3" "special case"]
noncomputable abbrev Hfunctor (U : Opens X) (n : ℕ) : SheafOfModules R ⥤ AddCommGrpCat :=
  (secF R U).rightDerived n

/-- The cohomology group `Hⁿ(U, F)`. -/
@[ega "0 12.1.1",
  sga "3 III 4.5" "R¹Γ(Y₀",
  sga "4 V 2.4.1" "special case",
  sga "4½ Cycle 1.1.3" "special case"]
noncomputable abbrev Hgroup (U : Opens X) (n : ℕ) (F : SheafOfModules R) : AddCommGrpCat :=
  (Hfunctor R U n).obj F

/-- The restriction natural transformation `Γ(V, -) ⟶ Γ(U, -)` for `U ≤ V`, induced by the
functoriality of `sheafSections` in the open. -/
noncomputable def secRestrict {U V : Opens X} (h : U ≤ V) : secF R V ⟶ secF R U :=
  Functor.whiskerLeft (SheafOfModules.toSheaf R)
    ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat).map (homOfLE h).op)

/-- Restriction on cohomology functors `Hⁿ(V, -) ⟶ Hⁿ(U, -)` for `U ≤ V`. -/
noncomputable def HrestrictNT {U V : Opens X} (h : U ≤ V) (n : ℕ) :
    Hfunctor R V n ⟶ Hfunctor R U n :=
  NatTrans.rightDerived (secRestrict R h) n

/-- The restriction map on cohomology groups `Hⁿ(V, F) ⟶ Hⁿ(U, F)`. -/
noncomputable def Hrestrict {U V : Opens X} (h : U ≤ V) (n : ℕ) (F : SheafOfModules R) :
    Hgroup R V n F ⟶ Hgroup R U n F :=
  (HrestrictNT R h n).app F

omit [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat]
    [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat] in
/-- **Open covers from covering sieves.** A covering sieve of an open subset `U` contains the
inclusions of the members of an open cover of `U`. -/
@[sga "4½ Arcata 1.1" "necessary direction", sga "4½ Arcata 1.6.4" "partial"]
lemma exists_opens_cover_of_mem_grothendieckTopology
    (U : Opens X) (S : Sieve U) (hS : S ∈ Opens.grothendieckTopology X U) :
    ∃ (I : Type u) (cover : I → Opens X) (hle : ∀ i, cover i ≤ U)
      (_ : ∀ i, S.arrows (homOfLE (hle i))),
      (⨆ i, cover i) = U := by
  refine ⟨Σ V : Opens X, {f : V ⟶ U // S.arrows f}, fun i ↦ i.1, fun i ↦ i.2.1.le,
    fun i ↦ i.2.2, le_antisymm (iSup_le fun i ↦ i.2.1.le) fun x hx ↦ ?_⟩
  obtain ⟨V, f, hf, hxV⟩ := hS x hx
  exact Opens.mem_iSup.2 ⟨⟨V, f, hf⟩, hxV⟩

end
