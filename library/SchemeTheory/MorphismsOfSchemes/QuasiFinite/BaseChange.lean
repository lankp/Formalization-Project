/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/QuasiFinite/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Preliminaries.CommutativeAlgebra.QuasiFinite.BaseChange
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Locus
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField
public import SchemeTheory.Schemes.BaseChange.Points

/-!
# Base change of the quasi-finite locus

* `AlgebraicGeometry.quasiFiniteLocus_eq_preimage_of_isPullback`: the quasi-finite locus of a base
  change is the preimage of the quasi-finite locus.

## References

* [Stacks Project, Tag 01TM](https://stacks.math.columbia.edu/tag/01TM)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

open scoped TensorProduct

open Limits

/-! ### Base change of the quasi-finite locus -/

/-- A morphism locally of finite type is quasi-finite at a point if and only if its ring map on
affine open neighbourhoods is at the corresponding prime. -/
private lemma quasiFiniteAt_iff_appLE_quasiFiniteAt {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (U : S.Opens) (hU : IsAffineOpen U) (V : X.Opens)
    (hV : IsAffineOpen V) (x : X) (hxV : x ∈ V) (hVU : V ≤ f ⁻¹ᵁ U) :
    quasiFiniteAt f x ↔
      (f.appLE U V hVU).hom.QuasiFiniteAt (hV.primeIdealOf ⟨x, hxV⟩).asIdeal := by
  refine ⟨fun ⟨_, hq⟩ => hq.quasiFiniteAt hV hU hVU hxV, fun hq => ?_⟩
  exact (quasiFiniteAt_iff_exists_affineOpens f x).mpr
    ⟨⟨U, by simpa [Scheme.affineOpens] using hU⟩,
      ⟨V, by simpa [Scheme.affineOpens] using hV⟩, hxV, hVU,
      f.finiteType_appLE hU hV hVU, hq⟩

/-- A restriction of `f` to opens of source and target is quasi-finite at a point if and only if `f`
is. -/
private lemma quasiFiniteAt_resLE_iff {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    (U : S.Opens) (V : X.Opens) (hVU : V ≤ f ⁻¹ᵁ U) (x : V.toScheme) :
    quasiFiniteAt (f.resLE U V hVU) x ↔ quasiFiniteAt f (V.ι x) := by
  have hbase : (f.resLE U V hVU).QuasiFiniteAt x ↔ f.QuasiFiniteAt (V.ι x) := by
    rw [← Scheme.Hom.quasiFiniteAt_comp_iff (g := U.ι), Scheme.Hom.resLE_comp_ι,
      Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion]
  simpa [quasiFiniteAt, finiteTypeAt_of_locallyOfFiniteType] using hbase

/-- The map of `f` on sections over the whole schemes is its map on global sections. -/
private lemma appLE_top_top {X Y : Scheme.{u}} (f : X ⟶ Y) :
    f.appLE ⊤ ⊤ (by simp) = f.appTop :=
  f.appLE_eq_app

/-- For an algebra of finite type, being quasi-finite at a prime of a base change is being
quasi-finite at the prime below. -/
private lemma quasiFiniteAt_iff_of_isPushout {R A B C : Type*} [CommRing R] [CommRing A]
    [CommRing B] [CommRing C] [Algebra R A] [Algebra R B] [Algebra R C] [Algebra A C]
    [Algebra B C] [IsScalarTower R A C] [IsScalarTower R B C] [Algebra.IsPushout R B A C]
    [Algebra.FiniteType R A] (qA : Ideal A) [qA.IsPrime] (qC : Ideal C) [qC.IsPrime]
    (hq : qA = qC.comap (algebraMap A C)) :
    Algebra.QuasiFiniteAt R qA ↔ Algebra.QuasiFiniteAt B qC := by
  let e := Algebra.IsPushout.equiv R B A C
  let qT := qC.comap e.toRingEquiv.toRingHom
  have hcomp : e.toRingEquiv.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom =
      algebraMap A C := by
    ext a
    simpa [e] using Algebra.IsPushout.equiv_tmul R B A C (1 : B) a
  have hqT : qA = qT.comap Algebra.TensorProduct.includeRight.toRingHom := by
    rwa [Ideal.comap_comap, hcomp]
  have hEq : Algebra.QuasiFiniteAt B qC ↔ Algebra.QuasiFiniteAt B qT := by
    refine ⟨fun _ => inferInstance, fun _ => ?_⟩
    have hh : qT.comap e.symm.toRingEquiv.toRingHom = qC := by
      ext x
      simp [qT]
    simpa only [hh] using
      (inferInstance : Algebra.QuasiFiniteAt B (qT.comap e.symm.toRingEquiv.toRingHom))
  exact (Algebra.quasiFiniteAt_baseChange_iff B qA qT hqT).symm.trans hEq.symm

/-- The statement of `quasiFiniteAt_isPullback_iff` for affine schemes. -/
private lemma quasiFiniteAt_isPullback_of_isAffine {P X Y Z : Scheme.{u}} {fst : P ⟶ X}
    {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} [IsAffine X] [IsAffine Y] [IsAffine Z]
    (h : IsPullback fst snd f g) [LocallyOfFiniteType f] (p : P) :
    quasiFiniteAt f (fst p) ↔ quasiFiniteAt snd p := by
  have : LocallyOfFiniteType snd := MorphismProperty.of_isPullback h ‹_›
  have : IsAffine P := IsAffine.of_isPullback h
  have hX := isAffineOpen_top X
  have hpush := isPushout_appTop_of_isPullback h
  let R := (Γ(Z, ⊤)).1
  let A := (Γ(X, ⊤)).1
  let B := (Γ(Y, ⊤)).1
  let C := (Γ(P, ⊤)).1
  let qA : Ideal A := (hX.primeIdealOf ⟨fst p, by simp⟩).asIdeal
  let qC : Ideal C := ((isAffineOpen_top P).primeIdealOf ⟨p, by simp⟩).asIdeal
  algebraize [f.appTop.hom, g.appTop.hom, fst.appTop.hom, snd.appTop.hom,
    fst.appTop.hom.comp f.appTop.hom]
  let : IsScalarTower R B C := .of_algebraMap_eq
    (RingHom.congr_fun (congrArg CommRingCat.Hom.hom hpush.w))
  let : Algebra.IsPushout R B A C := CommRingCat.isPushout_iff_isPushout.mp <| by
    simpa [R, A, B, C, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom] using hpush.flip
  let : Algebra.FiniteType R A := by
    have := f.finiteType_appLE (isAffineOpen_top Z) hX (by simp)
    rwa [appLE_top_top f] at this
  have hcomap : qA = qC.comap (algebraMap A C) := by
    have hpoint := IsAffineOpen.comap_primeIdealOf_appLE ⊤ hX ⊤ (isAffineOpen_top P)
      (f := fst) (x := p) (by simp) (by simp)
    simpa [qA, qC, appLE_top_top, RingHom.algebraMap_toAlgebra] using
      (congrArg PrimeSpectrum.asIdeal hpoint).symm
  have hring := quasiFiniteAt_iff_of_isPushout (R := R) (A := A) (B := B) (C := C) qA qC hcomap
  have hf := quasiFiniteAt_iff_appLE_quasiFiniteAt f ⊤ (isAffineOpen_top _) ⊤ hX (fst p)
    (by simp) (by simp)
  have hsnd := quasiFiniteAt_iff_appLE_quasiFiniteAt snd ⊤ (isAffineOpen_top _) ⊤
    (isAffineOpen_top _) p (by simp) (by simp)
  exact (hf.trans (by simpa [Scheme.Hom.appLE, Scheme.Hom.appTop] using hring)).trans hsnd.symm

/-- A base change of a morphism `f` locally of finite type is quasi-finite at a point if and only if
`f` is quasi-finite at its image. -/
@[sga "3 V 7.4"]
private lemma quasiFiniteAt_isPullback_iff {X S S' X' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S}
    {f' : X' ⟶ S'} {g' : X' ⟶ X} [LocallyOfFiniteType f] (sq : IsPullback g' f' f g) (x' : X') :
    quasiFiniteAt f' x' ↔ quasiFiniteAt f (g' x') := by
  have hsquare : f (g' x') = g (f' x') := by
    simpa only [Scheme.Hom.comp_apply] using congrArg (fun k : X' ⟶ S => k x') sq.w
  obtain ⟨-, ⟨U, hU, rfl⟩, hsU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f (g' x'))) isOpen_univ
  have hs'U : f' x' ∈ g ⁻¹ᵁ U := by
    change g (f' x') ∈ U
    exact hsquare ▸ hsU
  obtain ⟨-, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hsU (f ⁻¹ᵁ U).2
  obtain ⟨-, ⟨W, hW, rfl⟩, hs'W, hWU⟩ :=
    S'.isBasis_affineOpens.exists_subset_of_mem_open hs'U (g ⁻¹ᵁ U).2
  let V' : X'.Opens := g' ⁻¹ᵁ V ⊓ f' ⁻¹ᵁ W
  have hxV' : x' ∈ V' := ⟨hxV, hs'W⟩
  let pV : Scheme.Opens.toScheme V := ⟨g' x', hxV⟩
  let p' : Scheme.Opens.toScheme V' := ⟨x', hxV'⟩
  have hres := Scheme.Hom.isPullback_resLE sq hWU hVU (UY := V') rfl
  have : LocallyOfFiniteType f' :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback sq ‹LocallyOfFiniteType f›
  have : IsAffine (Scheme.Opens.toScheme V) := hV
  have : IsAffine (Scheme.Opens.toScheme W) := hW
  have : IsAffine (Scheme.Opens.toScheme U) := hU
  have : LocallyOfFiniteType (f.resLE U V hVU) := instLocallyOfFiniteTypeResLE f V U hVU
  have hloc := quasiFiniteAt_isPullback_of_isAffine hres p'
  have hleft := quasiFiniteAt_resLE_iff f U V hVU pV
  have hright := quasiFiniteAt_resLE_iff f' W V' (by simp [V']) p'
  have hpointV : (g'.resLE V V' (by simp [V'])) p' = pV :=
    Subtype.ext (g'.coe_resLE_apply (e := by simp [V']) p')
  rw [hpointV] at hloc
  exact hright.symm.trans (hloc.symm.trans hleft)

/-- **Stacks 01TM (1).** The quasi-finite locus of a base change of a morphism locally of finite
type is the preimage of its quasi-finite locus. -/
@[stacks 01TM "part (1)"]
public theorem quasiFiniteLocus_eq_preimage_of_isPullback {X S S' X' : Scheme.{u}} {f : X ⟶ S}
    {g : S' ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X} [LocallyOfFiniteType f]
    (sq : IsPullback g' f' f g) : quasiFiniteLocus f' = g' ⁻¹ᵁ quasiFiniteLocus f := by
  have h : ∀ x' : X', x' ∈ quasiFiniteLocus f' ↔ g' x' ∈ quasiFiniteLocus f := fun x' => by
    rw [mem_quasiFiniteLocus_iff, mem_quasiFiniteLocus_iff]
    exact quasiFiniteAt_isPullback_iff sq x'
  exact TopologicalSpace.Opens.ext (Set.ext h)

add_to_stacks 01TM "parts (2) and (3), local finite-type condition"
  AlgebraicGeometry.locallyOfFiniteType_isStableUnderBaseChange

add_to_stacks 01TM "parts (2) and (3), fiber-isolation condition"
  AlgebraicGeometry.instIsStableUnderBaseChangeSchemeLocallyQuasiFinite
add_to_sga "3 V 7.4" "special case"
  AlgebraicGeometry.instIsStableUnderBaseChangeSchemeLocallyQuasiFinite
add_to_sga "3 VIB 10.1" "sufficiency"
  AlgebraicGeometry.instIsStableUnderBaseChangeSchemeLocallyQuasiFinite
add_to_sga "3 VIB 2.8" "(i) ⇒ (ii), partial"
  AlgebraicGeometry.instIsStableUnderBaseChangeSchemeLocallyQuasiFinite
add_to_ega "II 6.2.4" "(iii)" AlgebraicGeometry.instIsStableUnderBaseChangeSchemeLocallyQuasiFinite

add_to_stacks 01TM "part (3), quasi-compact condition"
  AlgebraicGeometry.quasiCompact_isStableUnderBaseChange

end AlgebraicGeometry
