/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/WeilCohomology/ChernClasses/SplittingPrinciple.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexSyntomicDescent
public import Preliminaries.CohomologyOfSheaves.Sheaves.Functors.Module.FlatPullback
public import Preliminaries.SheavesOfModules.InvertibleRankOneIff.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.WeilCohomology.ChernClasses.Situation
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionEuler.Basic
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic

/-!
# The splitting principle for a family of finite locally free modules

In the standing situation of Stacks Section 45.12, finitely many finite locally free modules
`ℰ_i` of ranks `r_i` on one object `X` of `𝒞` can be split *simultaneously*: there is a single
morphism `p : P ⟶ X` of `𝒞` such that `p^* : A(X) ⟶ A(P)` is injective and every `p^*ℰ_i`
carries a filtration of length `r_i` whose successive quotients are invertible.

The induction is on `∑ rᵢ`. When every rank is at most one there is nothing to do and `p` is the
identity, each `ℰ_i` being zero or invertible. Otherwise one rank exceeds one; the projective
bundle of that module splits an invertible quotient off it and lowers its rank by one, and the
inductive hypothesis is applied to the tautological kernel together with the pullbacks of the
other modules.

## Main results

* `DCAG.WeilCohomology.isZero_of_isFiniteLocallyFreeOfRank_zero`: a finite locally free module
  of rank zero is a zero object, which is the length-zero case of a filtration.

## Implementation notes

A filtration `0 = 𝓕₀ ⊆ 𝓕₁ ⊆ … ⊆ 𝓕_r = ℰ` with invertible successive quotients is recorded
inductively, by the short exact sequence `0 ⟶ 𝓕_{r-1} ⟶ ℰ ⟶ 𝓛_r ⟶ 0` of its top step together
with a filtration of `𝓕_{r-1}` of length `r - 1`. At length zero the empty list of quotients
forces `ℰ` itself to vanish, so that is what the base constructor asks for. Each step also
records that the module it filters is finite locally free; that is not a consequence of the other
fields — an extension of a finite locally free module by an invertible one is finite locally free
only because the sequence is locally split, which is not available here — and it is what lets the
filtration be read in the `K`-group of Tag 0FDK.

Invertibility is `AlgebraicGeometry.SheafOfModules.IsInvertible`, the class carrying Tag 01CS in
which the tautological module of a projective bundle is stated. The repository's other class with
that label, `DCAG.SheafOfModules.IsInvertible`, is the one in which stability of invertibility
under pullback is available, so the two are exchanged through
`DCAG.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible` where that
stability is used.

Flatness of the projection of a projective bundle is used, and is not decoration: extending a
filtration of the tautological kernel to one of `p^*ℰ` requires the tautological sequence to stay
exact after the further pullback supplied by the inductive hypothesis, which is exactness of flat
pullback, Tag 02N4.

Injectivity of `p^*` is not assumed: it is `DCAG.WeilCohomology.ChernSetup.injective_pull_proj`,
deduced from the projective bundle formula, which is condition (4) of the situation.

The ranks are constant, as in the source, which writes `ℰ_i` for a locally free module "of rank
`r_i`". The source reduces an arbitrary finite locally free module to this case by condition (2);
that
condition is not part of `DCAG.WeilCohomology.ChernSetup`, so the reduction is not available and
the
constant rank is a hypothesis here.

## References

* [Stacks Project, Tag 0FI7](https://stacks.math.columbia.edu/tag/0FI7)
* [Stacks Project, Tag 0FI4](https://stacks.math.columbia.edu/tag/0FI4)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 02N4](https://stacks.math.columbia.edu/tag/02N4)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped ZeroObject

universe u v v₁ w

namespace DCAG.WeilCohomology

/-! ### Finite local freeness of rank zero and of rank one -/

/-- A section of a sheaf of modules which vanishes on a neighbourhood of every point of its
domain vanishes: the open sets on which it vanishes cover the domain, and a sheaf is separated
for that covering. -/
private theorem section_eq_zero_of_locally_zero {X : Scheme.{u}} (M : X.Modules) {U : Opens X}
    (s : Γ(M, U))
    (hs : ∀ x ∈ U, ∃ (V : Opens X) (hVU : V ≤ U),
      x ∈ V ∧ M.val.restrictₛₗ (homOfLE hVU).op s = 0) : s = 0 := by
  have hsheaf : Presieve.IsSheaf (Opens.grothendieckTopology X)
      (M.val.presheaf ⋙ forget AddCommGrpCat) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      (GrothendieckTopology.HasSheafCompose.isSheaf _ M.isSheaf)
  choose V hVU hxV hzero using fun x : U => hs x.1 x.2
  apply (hsheaf.isSheafFor (.ofArrows V fun x => homOfLE (hVU x)) ?_).isSeparatedFor.ext
  · rintro _ _ ⟨x⟩
    change M.val.restrictₛₗ (homOfLE (hVU x)).op s =
      M.val.restrictₛₗ (homOfLE (hVU x)).op 0
    rw [hzero, map_zero]
  · intro x hx
    exact ⟨V ⟨x, hx⟩, homOfLE (hVU _), Sieve.ofArrows_mk _ _ _, hxV _⟩

/-- **A finite locally free module of rank zero is a zero object.** On each member of a
trivialising cover the module is free on an empty basis, hence zero there, so every section
vanishes locally and therefore vanishes. -/
theorem isZero_of_isFiniteLocallyFreeOfRank_zero {X : Scheme.{u}} (M : X.Modules)
    (hM : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M 0) : IsZero M := by
  classical
  obtain ⟨q, hq, hrank⟩ := hM.exists_isFiniteLocallyFreeOfRankData
  have hlocal (i : q.I) : IsZero (M.over (q.X i)) := by
    have hfree : IsZero (SheafOfModules.free
        (R := X.ringCatSheaf.over (q.X i)) (q.generators i).I) := by
      have : IsEmpty (q.generators i).I := ⟨fun j => Fin.elim0 ((hrank i).some j)⟩
      have : ∀ N : SheafOfModules (X.ringCatSheaf.over (q.X i)),
          Unique (SheafOfModules.free (R := X.ringCatSheaf.over (q.X i))
            (q.generators i).I ⟶ N) := fun N => Equiv.unique N.freeHomEquiv
      exact IsInitial.isZero (IsInitial.ofUnique _)
    have : IsIso (q.generators i).π := hq.isIso i
    exact IsZero.of_iso hfree (asIso (q.generators i).π).symm
  apply (IsZero.iff_id_eq_zero M).2
  ext U s
  apply section_eq_zero_of_locally_zero M s
  intro x hx
  have hcover : (⨆ i, q.X i) = ⊤ := (Opens.coversTop_iff _ _).1 q.coversTop
  obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (hcover ▸ trivial : x ∈ ⨆ i, q.X i)
  have hVq : U ⊓ q.X i ≤ q.X i := inf_le_right
  have hzeroAt : IsZero ((PresheafOfModules.evaluation (X.ringCatSheaf.over (q.X i)).obj
      (Opposite.op (Over.mk (homOfLE hVq)))).obj ((SheafOfModules.forget
        (X.ringCatSheaf.over (q.X i))).obj (M.over (q.X i)))) :=
    Functor.map_isZero _ (Functor.map_isZero _ (hlocal i))
  have hsub : Subsingleton (Γ(M, U ⊓ q.X i)) := by
    change Subsingleton (↑(((M.over (q.X i)).val.obj
      (Opposite.op (Over.mk (homOfLE hVq))))))
    exact ModuleCat.subsingleton_of_isZero hzeroAt
  exact ⟨U ⊓ q.X i, inf_le_left, ⟨hx, hxi⟩, hsub.elim _ 0⟩

/-! ### Flat pullback -/

/-- **A short exact sequence of sheaves of modules stays short exact after flat pullback.** -/
theorem shortExact_map_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
    (s : ShortComplex Y.Modules) (hs : s.ShortExact) :
    (s.map (Scheme.Modules.pullback f)).ShortExact :=
  @ShortComplex.ShortExact.map_of_exact _ _ _ _ _ _ _ hs (Scheme.Modules.pullback f)
    inferInstance (AlgebraicGeometry.preservesFiniteLimits_modulesPullback_of_flat f) inferInstance

/-- The pullback of an invertible module is invertible, at the Tag 01CS spelling in which the
filtrations above are stated. -/
theorem isInvertible_pullback_obj {X Y : Scheme.{u}} (f : X ⟶ Y) (L : Y.Modules)
    (hL : AlgebraicGeometry.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L) :
    AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      ((Scheme.Modules.pullback f).obj L) :=
  (DCAG.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible _ _ _).mp
    (@DCAG.Modules.isInvertible_pullback _ _ f L
      ((DCAG.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible
        _ _ _).mpr hL))

end DCAG.WeilCohomology

end
