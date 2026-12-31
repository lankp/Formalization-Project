/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/FiltrationElementarySquares.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationSizeBounds
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.OpenEnlargement
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.QcqsInduction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# The filtration of an algebraic space by elementary distinguished squares

A quasi-compact quasi-separated algebraic space `X` has a finite filtration by open subspaces
`X = U 0 ⊇ U 1 ⊇ ⋯ ⊇ U n = ∅` and quasi-compact separated schemes `V p` with étale morphisms
`V p ⟶ U p` such that `U (p + 1)` and `V p` form an elementary distinguished square on `U p`.  The
size of `V p` is at most that of a given étale atlas of `X`.

## Main results

* `AlgebraicGeometry.Space.size_le_of_isEtale_of_atlas`: a quasi-compact scheme étale over `X` is at
  most as large as an étale atlas of `X`.
* `AlgebraicGeometry.Space.exists_finiteFiltration_isElementaryDistinguishedSquare`: the filtration.

## References

* [Stacks Project, Tag 07ST](https://stacks.math.columbia.edu/tag/07ST)
* [Stacks Project, Tag 08GM](https://stacks.math.columbia.edu/tag/08GM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Cardinal

universe u

namespace AlgebraicGeometry.Space

/-- Let `a : A ⟶ X` be a surjective étale morphism from a scheme to an algebraic space.  A
quasi-compact scheme `V` that is étale over `X` has size at most that of `A`. -/
theorem size_le_of_isEtale_of_atlas (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {A V : BigFppfOver B S hS} {a : yoneda.obj A ⟶ X}
    (haSurj : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (haEtale : IsEtale B S hS a)
    [CompactSpace ((BigFppfOver.toScheme B S hS).obj V)]
    {g : yoneda.obj V ⟶ X} (hg : IsEtale B S hS g) :
    ((BigFppfOver.toScheme B S hS).obj V).size ≤
      ((BigFppfOver.toScheme B S hS).obj A).size := by
  let q := BigFppfOver.toScheme B S hS
  have haE := (isEtale_iff_presheaf_of_yoneda B S hS a).1 haEtale
  have hgE := (isEtale_iff_presheaf_of_yoneda B S hS g).1 hg
  have hs : Surjective (q.map (haSurj.rep.snd g)) := haSurj.property_snd g
  have he : Etale (q.map (haSurj.rep.snd g)) :=
    haE.property g (haSurj.rep.fst g) (haSurj.rep.snd g) (haSurj.rep.isPullback g)
  have hp : Etale (q.map (haSurj.rep.fst' g)) :=
    hgE.property a (yoneda.map (haSurj.rep.snd g)) (haSurj.rep.fst' g)
      (haSurj.rep.isPullback' g).flip
  let E : FppfCovering.{0} (q.obj V) :=
    ⟨PUnit, fun _ ↦ q.obj (haSurj.rep.pullback g), fun _ ↦ q.map (haSurj.rep.snd g),
      fun _ ↦ inferInstance, fun _ ↦ inferInstance,
      fun v ↦ by obtain ⟨x, hx⟩ := hs.surj v; exact ⟨PUnit.unit, x, hx⟩⟩
  exact size_le_of_compact_of_fppf_factorsThrough (q.map (haSurj.rep.fst' g))
    (q.map (haSurj.rep.snd g)) E (fun _ ↦ 𝟙 _) (fun _ ↦ Category.id_comp _)

/-- Let `X` be a quasi-compact quasi-separated algebraic space with a surjective étale morphism `a
: A ⟶ X` from a scheme.  There are open subspaces `X = U 0 ⊇ U 1 ⊇ ⋯ ⊇ U n = ∅` and for each `p <
n` a quasi-compact separated scheme `V p` with a surjective étale morphism `V p ⟶ U p` such that
`U (p + 1)` and `V p` form an elementary distinguished square on `U p` (Stacks 07ST and
08GM).  Each `U p` is quasi-compact, and the size of `V p` is at most that of `A`. -/
theorem exists_finiteFiltration_isElementaryDistinguishedSquare
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)
    (hqc : IsQuasiCompactSpace B S hS X)
    (hqs : IsAbsolutelyQuasiSeparated B S hS X)
    (A : BigFppfOver B S hS) (a : yoneda.obj A ⟶ X)
    (haSurj : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (haEtale : IsEtale B S hS a) :
    ∃ (n : ℕ) (U : ℕ → Subfunctor X) (V : Fin n → BigFppfOver B S hS)
      (f : ∀ p : Fin n, yoneda.obj (V p) ⟶ (U p.val).toFunctor),
      U 0 = ⊤ ∧
      U n = (⊥ : Subfunctor X).sheafify (BigFppfOver.topology B S hS) ∧
      Nonempty ((U n).toFunctor ≅ yoneda.obj (BigFppfOver.empty B S hS)) ∧
      (∀ p ≤ n, IsOpenSubspace B S hS (U p)) ∧
      (∀ p < n, U (p + 1) ≤ U p) ∧
      ∀ p : Fin n,
        (∃ hW : IsAlgebraicSpace B S hS (U p.val).toFunctor,
          IsElementaryDistinguishedSquare B S hS hW
            ((U (p.val + 1)).preimage (U p.val).ι) (f p)) ∧
        (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf (f p) ∧
        IsEtale B S hS (f p) ∧
        CompactSpace ((BigFppfOver.toScheme B S hS).obj (V p)) ∧
        Scheme.IsSeparated ((BigFppfOver.toScheme B S hS).obj (V p)) ∧
        ((BigFppfOver.toScheme B S hS).obj (V p)).size ≤
          max ℵ₀ ((BigFppfOver.toScheme B S hS).obj A).size ∧
        IsQuasiCompactSpace B S hS (U p.val).toFunctor := by
  classical
  obtain ⟨n, U, -, hUzero, hUn, hUopen, hUnested, T, V, f, hdata⟩ :=
    exists_finiteFiltration_of_isQuasiCompactSpace B S hS X hX hqc hqs
  refine ⟨n, U, V, f, hUzero, hUn,
    by rw [hUn]; exact nonempty_sheafify_bot_iso_initialObj B S hS X hX,
    hUopen, hUnested, fun i ↦ ?_⟩
  obtain ⟨hTclosed, hTsupport, hTred, hVcompact, hVsep, hsurj, hf, hpb⟩ := hdata i
  have hp : i.val < n := i.isLt
  have hUp := hUopen i.val hp.le
  have hsq := isElementaryDistinguishedSquare_of_reducedStratum B S hS
    (isAlgebraicSpace_yoneda B S hS (V i)) (U (i.val + 1)) (U i.val) (hUopen (i.val + 1) hp)
    hUp (hUnested i.val hp) (T i) hTclosed hTsupport hTred (f i) hf hpb
  rw [← preimage_eq_range_homOfLe] at hsq
  have hsize : ((BigFppfOver.toScheme B S hS).obj (V i)).size ≤
      ((BigFppfOver.toScheme B S hS).obj A).size :=
    size_le_of_isEtale_of_atlas B S hS haSurj haEtale
      (isEtale_comp B S hS hf (isEtale_of_isOpenImmersion B S hS hUp.2))
  exact ⟨⟨hUp.1, hsq⟩, hsurj, hf, hVcompact, hVsep, le_max_of_le_right hsize,
    ⟨V i, f i, hVcompact, hsurj, hf⟩⟩

end AlgebraicGeometry.Space

end
