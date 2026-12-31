/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/WeaklyEtale/Characterization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Etale.Weakly
public import Preliminaries.CommutativeAlgebra.MinimalPrimes.Reduced
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Module
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.FormallyUnramified

/-!
# Characterizations of weakly étale morphisms

## Main results

* `AlgebraicGeometry.weaklyEtale_tfae`: weakly étale morphisms by affine opens and by coverings.
* `AlgebraicGeometry.weaklyEtale_specMap_iff`: `Spec` of a ring map is weakly étale if and only if
  the ring map is.
* `AlgebraicGeometry.instFormallyUnramified`: a weakly étale morphism is formally unramified.

## References

* [Stacks Project, Tag 094S](094S)
* [Stacks Project, Tag 094W](094W)
* [Stacks Project, Tag 094Y](094Y)
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

private local instance : MorphismProperty.RespectsIso
    (fun {_ _ : CommRingCat.{u}} f ↦ WeaklyEtale (Spec.map f)) :=
  MorphismProperty.RespectsIso.of_respects_arrow_iso _ fun f g e hf ↦
    (MorphismProperty.arrow_mk_iso_iff (P := @WeaklyEtale)
      (Arrow.isoMk (Scheme.Spec.mapIso (asIso e.inv.right).op)
        (Scheme.Spec.mapIso (asIso e.inv.left).op) (by
        change Spec.map e.inv.right ≫ Spec.map g.hom =
          Spec.map f.hom ≫ Spec.map e.inv.left
        simpa only [← Spec.map_comp] using (congrArg Spec.map e.inv.w).symm))).mp hf

/-- The morphism `Spec S ⟶ Spec R` is weakly étale if and only if `R ⟶ S` is. -/
theorem weaklyEtale_specMap_iff {R S : CommRingCat.{u}} (f : R ⟶ S) :
    WeaklyEtale (Spec.map f) ↔
      @Algebra.WeaklyEtale R S _ _ f.hom.toAlgebra := by
  algebraize [f.hom]
  have : MorphismProperty.RespectsIso (@Flat) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  rw [AlgebraicGeometry.weaklyEtale_iff, Algebra.weaklyEtale_iff,
    Flat.SpecMap_iff, show f = CommRingCat.ofHom (algebraMap R S) from rfl,
    diagonal_SpecMap R S,
    MorphismProperty.cancel_right_of_respectsIso (P := (@Flat)), Flat.SpecMap_iff]
  exact and_congr RingHom.flat_algebraMap_iff Iff.rfl

private lemma weaklyEtale_iff_appLE {X Y : Scheme.{u}} (f : X ⟶ Y)
    (V : Y.Opens) (U : X.Opens) (e : U ≤ f ⁻¹ᵁ V)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    WeaklyEtale (f.resLE V U e) ↔
      @Algebra.WeaklyEtale Γ(Y, V) Γ(X, U) _ _ (f.appLE V U e).hom.toAlgebra := by
  have : IsAffine U := hU
  have : IsAffine V := hV
  calc
    WeaklyEtale (f.resLE V U e) ↔
        WeaklyEtale (Spec.map (f.resLE V U e).appTop) :=
      MorphismProperty.arrow_mk_iso_iff (P := @WeaklyEtale)
        (arrowIsoSpecΓOfIsAffine (f.resLE V U e))
    _ ↔ WeaklyEtale (Spec.map (f.appLE V U e)) :=
      MorphismProperty.arrow_mk_iso_iff
        (P := fun {_ _} g ↦ WeaklyEtale (Spec.map g)) (arrowResLEAppIso f V U e)
    _ ↔ _ := weaklyEtale_specMap_iff _

/-- Let the opens `U i` cover the inverse image of `V`.  If each `U i ⟶ V` is weakly étale, then so
is the restriction of `f` over `V`. -/
private lemma weaklyEtale_morphismRestrict_of_iSup_eq {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens)
    {I : Type u} (U : I → X.Opens) (hU : (⨆ i, U i) = f ⁻¹ᵁ V)
    (h : ∀ i, WeaklyEtale (f.resLE V (U i) ((le_iSup U i).trans hU.le))) :
    WeaklyEtale (f ∣_ V) := by
  let g := f.resLE V (⨆ i, U i) hU.le
  have hg : WeaklyEtale g := by
    refine IsZariskiLocalAtSource.of_openCover (P := @WeaklyEtale)
      (𝒰 := Scheme.Opens.iSupOpenCover U) fun i ↦ ?_
    have hi : X.homOfLE (le_iSup U i) ≫ g = f.resLE V (U i) ((le_iSup U i).trans hU.le) := by
      rw [← cancel_mono V.ι]
      simp [g, Scheme.Hom.resLE, Category.assoc]
    change WeaklyEtale (X.homOfLE (le_iSup U i) ≫ g)
    exact hi ▸ h i
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @WeaklyEtale)
    (X.isoOfEq hU).hom (f ∣_ V)).mp hg

/-- A morphism of schemes is weakly étale if and only if all its maps on sections of affine opens
are, if and only if this holds for the members of some covering by opens, or by affine opens. -/
@[stacks 094S "equivalent conditions"]
theorem weaklyEtale_tfae {X S : Scheme.{u}} (f : X ⟶ S) :
    let weaklyEtaleOn := fun (V : S.Opens) (U : X.Opens) (e : U ≤ f ⁻¹ᵁ V) ↦
      @Algebra.WeaklyEtale Γ(S, V) Γ(X, U) _ _ (f.appLE V U e).hom.toAlgebra
    List.TFAE [
      WeaklyEtale f,
      ∀ (U : X.Opens), IsAffineOpen U →
        ∀ (V : S.Opens), IsAffineOpen V →
          ∀ (e : U ≤ f ⁻¹ᵁ V), weaklyEtaleOn V U e,
      ∃ (J : Type u) (V : J → S.Opens),
        IsOpenCover V ∧
          ∀ j, ∃ (I : Type u) (U : I → X.Opens)
            (hU : (⨆ i, U i) = f ⁻¹ᵁ (V j)),
            ∀ i, WeaklyEtale
              (f.resLE (V j) (U i) ((le_iSup U i).trans hU.le)),
      ∃ (J : Type u) (V : J → S.Opens),
        IsOpenCover V ∧
          (∀ j, IsAffineOpen (V j)) ∧
          ∀ j, ∃ (I : Type u) (U : I → X.Opens)
            (hU : (⨆ i, U i) = f ⁻¹ᵁ (V j)),
            (∀ i, IsAffineOpen (U i)) ∧
              ∀ i, weaklyEtaleOn (V j) (U i) ((le_iSup U i).trans hU.le)] := by
  dsimp only
  tfae_have 1 → 2 := fun _ U hU V hV e ↦
    (weaklyEtale_iff_appLE f V U e hU hV).mp inferInstance
  tfae_have 2 → 4 := by
    refine fun h ↦
      ⟨S.affineOpens, fun j ↦ j.1, iSup_affineOpens_eq_top S, fun j ↦ j.2, fun j ↦ ?_⟩
    obtain ⟨Us, hUs, hU⟩ := Opens.isBasis_iff_cover.mp X.isBasis_affineOpens (f ⁻¹ᵁ j.1)
    exact ⟨Us, (↑), (sSup_eq_iSup' _).symm.trans hU.symm, fun i ↦ hUs i.2,
      fun i ↦ h _ (hUs i.2) j.1 j.2 _⟩
  tfae_have 4 → 3 := by
    rintro ⟨J, V, hV, hVaff, h⟩
    refine ⟨J, V, hV, fun j ↦ ?_⟩
    obtain ⟨I, U, hU, hUaff, hw⟩ := h j
    exact ⟨I, U, hU, fun i ↦ (weaklyEtale_iff_appLE f (V j) (U i)
      ((le_iSup U i).trans hU.le) (hUaff i) (hVaff j)).mpr (hw i)⟩
  tfae_have 3 → 1 := by
    rintro ⟨J, V, hV, h⟩
    refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @WeaklyEtale) V hV).mpr fun j ↦ ?_
    obtain ⟨I, U, hU, hw⟩ := h j
    exact weaklyEtale_morphismRestrict_of_iSup_eq f (V j) U hU hw
  tfae_finish

add_to_stacks 094S "restriction to open subschemes"
  AlgebraicGeometry.WeaklyEtale.instResLE

/-- A weakly étale morphism of schemes is formally unramified. -/
@[stacks 094W]
instance instFormallyUnramified
    {X Y : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.WeaklyEtale f] :
    AlgebraicGeometry.FormallyUnramified f := by
  refine ⟨fun {U} hU {V} hV e ↦ ?_⟩
  let : Algebra Γ(Y, U) Γ(X, V) := (f.appLE U V e).hom.toAlgebra
  have h := ((weaklyEtale_tfae f).out 1 2).mp ‹WeaklyEtale f›
  exact Algebra.FormallyUnramified.of_flat_lmul _ _ (h V hV U hU e).flat_lmul'

end AlgebraicGeometry
