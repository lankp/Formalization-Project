/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/LocalOnSource/LargestOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.Order.CompletePartialOrder
public import SchemeTheory.Descent.LocalOnSource.Precomposition

/-!
# The largest open on which a morphism has a property

Let `P` be a property of morphisms of schemes that is étale local on the source. For `f : X ⟶ Y`
there is a largest open of `X` on which `f` has `P`, and it is compatible with étale morphisms to
`X`.

## Main definitions

* `AlgebraicGeometry.largestOpen`: the union of the opens on which `f` has `P`.

## Main results

* `AlgebraicGeometry.largestOpen_isGreatest_etale`: `f` has `P` on this open.
* `AlgebraicGeometry.preimage_largestOpen_etale`: its preimage under an étale morphism `g` is the
  largest open for `g ≫ f`.

## References

* [Stacks Project, Tag 0CEY](https://stacks.math.columbia.edu/tag/0CEY)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The union of the opens `U` of `X` such that the restriction of `f : X ⟶ Y` to `U` has `P`. If
`P` is étale local on the source, then `f` has `P` on it (`largestOpen_isGreatest_etale`). -/
@[stacks 0CEY "open locus"]
def largestOpen (P : MorphismProperty Scheme.{u}) {X Y : Scheme.{u}}
    (f : X ⟶ Y) : X.Opens :=
  sSup {U : X.Opens | P (U.ι ≫ f)}

/-- `largestOpen_isGreatest_etale` for the coverings by morphisms in a class `Q` that contains the
open immersions. -/
private theorem largestOpen_isGreatest_aux (P Q : MorphismProperty Scheme.{u})
    (K : Precoverage Scheme.{u}) [P.IsLocalAtSource K]
    (hK : K = Scheme.precoverage Q)
    (hOpen : ∀ {A B : Scheme.{u}} (i : A ⟶ B), IsOpenImmersion i → Q i)
    {X Y : Scheme.{u}} (f : X ⟶ Y) :
    IsGreatest {U : X.Opens | P (U.ι ≫ f)} (largestOpen P f) := by
  let S : Set X.Opens := {U | P (U.ι ≫ f)}
  let W : X.Opens := sSup S
  change IsGreatest S W
  refine ⟨?_, fun _ ↦ le_sSup⟩
  let a : (i : S) → i.1.toScheme ⟶ W.toScheme := fun i ↦ X.homOfLE (le_sSup i.2)
  have hcover : Presieve.ofArrows (fun i : S ↦ i.1.toScheme) a ∈ K W.toScheme := by
    rw [hK, Scheme.ofArrows_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, fun i ↦ hOpen (a i) inferInstance⟩
    obtain ⟨U, hU, hxU⟩ := TopologicalSpace.Opens.mem_sSup.mp x.2
    exact ⟨⟨U, hU⟩, ⟨x.1, hxU⟩, Subtype.ext (by simp [a])⟩
  apply MorphismProperty.IsLocalAtSource.of_forall_comp (P := P) (K := K) hcover
  rintro _ _ ⟨i⟩
  change P ((a i ≫ W.ι) ≫ f)
  rw [show a i ≫ W.ι = i.1.ι by simp [a]]
  exact i.2

/-- If `h ≫ f` has `P` for a morphism `h` in `Q` with image `U`, then so has the restriction of `f`
to `U`. -/
private theorem property_ι_comp_of_range_eq (P Q : MorphismProperty Scheme.{u})
    [P.IsLocalAtSource (Scheme.precoverage Q)] [Q.IsStableUnderBaseChange]
    {Z X Y : Scheme.{u}} (h : Z ⟶ X) (hQ : Q h) (f : X ⟶ Y) (hP : P (h ≫ f)) (U : X.Opens)
    (hU : (U : Set X) = Set.range h) : P (U.ι ≫ f) := by
  have hsub : Set.range h ⊆ Set.range U.ι := by rw [U.range_ι, hU]
  let q : Z ⟶ U.toScheme := IsOpenImmersion.lift U.ι h hsub
  have hfac : q ≫ U.ι = h := IsOpenImmersion.lift_fac U.ι h hsub
  have hcov : Presieve.ofArrows (fun _ : Unit ↦ Z) (fun _ ↦ q) ∈
      Scheme.precoverage Q U.toScheme := by
    rw [Scheme.ofArrows_mem_precoverage_iff]
    refine ⟨fun y ↦ ?_, fun _ ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsOpenImmersion.isPullback_lift_id h U.ι hsub).flip hQ⟩
    obtain ⟨z, hz⟩ : y.1 ∈ Set.range h := hU ▸ y.2
    refine ⟨(), z, U.ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hfac]
    exact hz
  refine MorphismProperty.IsLocalAtSource.of_forall_comp (P := P) hcov ?_
  rintro _ _ ⟨⟩
  rwa [← Category.assoc, hfac]

/-- `preimage_largestOpen_etale` for the coverings by morphisms in a class `Q` that contains the
open immersions, consists of open maps, and is stable under composition and base change. -/
private theorem preimage_largestOpen_aux (P Q : MorphismProperty Scheme.{u})
    (K : Precoverage Scheme.{u}) [P.IsLocalAtSource K]
    [Q.IsStableUnderComposition] [Q.IsStableUnderBaseChange]
    (hK : K = Scheme.precoverage Q)
    (hOpen : ∀ {A B : Scheme.{u}} (i : A ⟶ B), IsOpenImmersion i → Q i)
    (hOpenMap : ∀ {A B : Scheme.{u}} (g : A ⟶ B), Q g → IsOpenMap g)
    {X' X Y : Scheme.{u}} (g : X' ⟶ X) (hg : Q g) (f : X ⟶ Y) :
    g ⁻¹ᵁ largestOpen P f = largestOpen P (g ≫ f) := by
  have hQ : P.IsLocalAtSource (Scheme.precoverage Q) := hK ▸ ‹P.IsLocalAtSource K›
  let W : X.Opens := largestOpen P f
  let W' : X'.Opens := largestOpen P (g ≫ f)
  have hW := largestOpen_isGreatest_aux P Q K hK hOpen f
  have hW' := largestOpen_isGreatest_aux P Q K hK hOpen (g ≫ f)
  apply le_antisymm
  · let A : X'.Opens := g ⁻¹ᵁ W
    let a : A.toScheme ⟶ W.toScheme := g ∣_ W
    have ha : Q a := MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (isPullback_morphismRestrict g W).flip hg
    exact hW'.2 (by
      simpa [a, A, Category.assoc, morphismRestrict_ι] using
        precomp_of_precoverage Q P hQ a (W.ι ≫ f) ha (hOpen (𝟙 _) inferInstance) hW.1)
  · intro x hx
    let h : W'.toScheme ⟶ X := W'.ι ≫ g
    have hQh : Q h := MorphismProperty.comp_mem Q W'.ι g (hOpen W'.ι inferInstance) hg
    exact hW.2 (property_ι_comp_of_range_eq P Q h hQh f (by simpa [h] using hW'.1)
      ⟨Set.range h, (hOpenMap h hQh).isOpen_range⟩ rfl) ⟨⟨x, hx⟩, rfl⟩

/-- If `P` is étale local on the source, then `largestOpen P f` is the largest open on which `f` has
`P`. -/
@[stacks 0CEY "étale largest locus"]
theorem largestOpen_isGreatest_etale (P : MorphismProperty Scheme.{u})
    [P.IsLocalAtSource Scheme.etalePrecoverage] {X Y : Scheme.{u}} (f : X ⟶ Y) :
    IsGreatest {U : X.Opens | P (U.ι ≫ f)} (largestOpen P f) :=
  largestOpen_isGreatest_aux P (@Etale : MorphismProperty Scheme.{u})
    Scheme.etalePrecoverage rfl (fun _ _ ↦ inferInstance) f

/-- If `P` is étale local on the source and `g` is étale, then the preimage under `g` of the largest
open on which `f` has `P` is the largest open on which `g ≫ f` has `P`. -/
@[stacks 0CEY "étale inverse image"]
theorem preimage_largestOpen_etale (P : MorphismProperty Scheme.{u})
    [P.IsLocalAtSource Scheme.etalePrecoverage]
    {X' X Y : Scheme.{u}} (g : X' ⟶ X) (f : X ⟶ Y) [Etale g] :
    g ⁻¹ᵁ largestOpen P f = largestOpen P (g ≫ f) := by
  have : MorphismProperty.IsStableUnderComposition @Etale :=
    ⟨fun f' g' hf hg ↦ Etale.etale_comp g' (f := f')⟩
  exact preimage_largestOpen_aux P (@Etale : MorphismProperty Scheme.{u})
    Scheme.etalePrecoverage rfl (fun _ _ ↦ inferInstance)
    (fun i _ ↦ i.isOpenMap)
    g inferInstance f

end AlgebraicGeometry
