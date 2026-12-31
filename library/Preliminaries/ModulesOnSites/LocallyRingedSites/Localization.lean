/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/LocallyRingedSites/Localization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Relocalization
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Defs
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization

/-!
# The localization of a locally ringed site is locally ringed

## References

* [Stacks Project, Tag 04IH](https://stacks.math.columbia.edu/tag/04IH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

attribute [local instance] CategoryTheory.hasInitialSheafOfTypes

namespace AlgebraicGeometry.RingedSite

section EmptySheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- The restriction of the empty sheaf to `U` is initial. -/
private noncomputable def overPullbackEmptyTypeSheafIsInitial (U : C) :
    IsInitial ((J.overPullback (Type w) U).obj (CategoryTheory.emptySheaf J)) := by
  classical
  have h (G : Sheaf (J.over U) (Type w)) (V : Over U) (x : (⊥ : Sieve V.left) ∈ J V.left) :
      Unique (G.obj.obj (op V)) :=
    Types.isTerminalEquivUnique _ (G.isTerminalOfBotCover V (by
      rw [GrothendieckTopology.mem_over_iff]
      simpa using x))
  refine IsInitial.ofUniqueHom (fun G ↦ ⟨{
    app := fun V : (Over U)ᵒᵖ ↦ TypeCat.ofHom (fun x ↦ ?_)
    naturality := ?_ }⟩) ?_
  · exact (h G V.unop x.down.down).default
  · intro V W f
    ext x
    have := h G W.unop (by simpa using J.pullback_stable f.unop.left x.down.down)
    exact Subsingleton.elim _ _
  · intro G f
    ext V x
    have := h G V.unop x.down.down
    exact Subsingleton.elim _ _

/-- Restriction to `U` preserves the initial sheaf of sets. -/
private noncomputable def overPullbackInitialIso (U : C) :
    (J.overPullback (Type w) U).obj (⊥_ (Sheaf J (Type w))) ≅
      ⊥_ (Sheaf (J.over U) (Type w)) :=
  (J.overPullback (Type w) U).mapIso
      (initialIsInitial.uniqueUpToIso (CategoryTheory.emptySheafIsInitial J)) ≪≫
    (overPullbackEmptyTypeSheafIsInitial J U).uniqueUpToIso initialIsInitial

end EmptySheaf

/-- If each section `f` of `O` has locally `f` or `1 - f` a unit, then so does each section of
`O|_U`. -/
theorem locallyEitherUnit_over {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (O : Sheaf J CommRingCat.{w}) (U : C) (hO : LocallyEitherUnit O) :
    LocallyEitherUnit (O.over U) := by
  intro V f
  change O.obj.obj (op V.left) at f
  obtain ⟨S, hS, hP⟩ := hO V.left f
  refine ⟨(Sieve.overEquiv V).symm S, ?_, ?_⟩
  · rw [GrothendieckTopology.mem_over_iff]
    simpa using hS
  · intro W g hg
    change IsUnit (O.obj.map g.left.op f) ∨ IsUnit (O.obj.map g.left.op (1 - f))
    exact hP g.left (by simpa using hg)

/-- If `0` and `1` agree nowhere in `O`, then so in `O|_U`. -/
theorem isIso_oneIsNeverZero_over (X : RingedSite.{u, v, w}) (U : X.C)
    (hX : IsIso (oneIsNeverZero X)) :
    IsIso (oneIsNeverZero (X.over U)) := by
  let F := X.J.overPullback (Type w) U
  have h0 : F.map (zeroSection X) = zeroSection (X.over U) := by ext V x; rfl
  have h1 : F.map (oneSection X) = oneSection (X.over U) := by ext V x; rfl
  have hEq : equalizer (F.map (zeroSection X)) (F.map (oneSection X)) =
      equalizer (zeroSection (X.over U)) (oneSection (X.over U)) := by rw [h0, h1]; rfl
  let ieq := PreservesEqualizer.iso F (zeroSection X) (oneSection X) ≪≫ eqToIso hEq
  have : IsIso (oneIsNeverZero X) := hX
  have hc : (overPullbackInitialIso X.J U).inv ≫ F.map (oneIsNeverZero X) ≫ ieq.hom =
      oneIsNeverZero (X.over U) := initialIsInitial.hom_ext _ _
  rw [← hc]
  infer_instance

/-- The localization of a locally ringed site is locally ringed. -/
@[stacks 04IH "(1), first assertion: the localization `(C/U, O_U)` of a locally ringed site is
again a locally ringed site"]
theorem isLocallyRinged_over (X : RingedSite.{u, v, w}) (U : X.C)
    (hX : IsLocallyRinged X) : IsLocallyRinged (X.over U) :=
  ⟨isIso_oneIsNeverZero_over X U hX.1, locallyEitherUnit_over X.O U hX.2⟩

end AlgebraicGeometry.RingedSite
