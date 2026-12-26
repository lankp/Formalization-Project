/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Reflexivity.Basic
public import FourierMukai.Duality.OpenKernel
public import FourierMukai.AlgebraicSpace.InternalHom.CoheratorIndependence
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackSheafHomMapEtaleIso
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DerivedPullbackPerfect

/-!
# Stacks 0A9C for algebraic spaces: killing a map into an object supported off an open

A step of GL26 §2.4 (`sec:duality`) over algebraic spaces, towards the open locality of `p^×`
([Nee23, Lemma 5.20]; Stacks 0A9P).  **Stacks 0A9C**, case (2): let `X` be a quasi-compact and
quasi-separated algebraic space, `v : V ⟶ X` a quasi-compact open immersion, and `α : P ⟶ E` a
morphism of `D(𝒪_X)` with `P` pseudo-coherent and `E ∈ D^+_qc(X)` vanishing on `V`.  Then there are
a perfect `I` and `s : I ⟶ 𝒪_X`, invertible on `V`, with `I ⊗^L P ⟶ 𝒪_X ⊗^L P ≅ P ⟶ E` zero
(`exists_annihilator`).

The proof is the source's.  `R = R𝓗om(P, E)` has quasi-coherent cohomology (Stacks 0A8A) and
vanishes on `V` (`Lv^*R ≅ R𝓗om(Lv^*P, Lv^*E) = 0`, `v` étale: AxiomMath's
`isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale`).  The transpose `α' : 𝒪_X ⟶ R` of
`𝒪_X ⊗ P ≅ P ⟶ E` under `- ⊗ P ⊣ R𝓗om(P, -)` (Stacks 08J8, `AlgebraicSpace.tensorSheafHomAdj`) goes
out of the compact object `𝒪_X` (Stacks 09M8; `isPerfect_unit`), so it is killed by a compact
`s : I ⟶ 𝒪_X` invertible on `V` (`exists_kill_open`, the core of 0A9C); naturality of the adjunction
turns `s ≫ α' = 0` into the vanishing of `I ⊗ P ⟶ P ⟶ E`.

## Main results

* `isZero_pull_sheafHomObj_of_isEtale`: `Lv^*𝐑𝓗om(P, E) = 0` if `v` is étale and `Lv^*E = 0`.
* `exists_annihilator`: Stacks 0A9C (case (2)).

## References

* [Nee23] Lemma 5.20.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08J8, 09M8, 0A8A, 0A9C, 0A9P.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space Opposite

namespace FourierMukai.Duality

open FourierMukai.AlgebraicSpace

open FourierMukai.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {V X : AlgebraicSpaces B S hS} (v : V ⟶ X)
  (hv : IsOpenImmersion B S hS v.hom) (hvqc : IsQuasiCompact B S hS v.hom)
  (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)

/-- `Lv^*𝐑𝓗om(P, E) ≅ 𝐑𝓗om(Lv^*P, Lv^*E)` vanishes if `v` is étale and `Lv^*E = 0`. -/
theorem isZero_pull_sheafHomObj_of_isEtale (hv : IsEtale B S hS v.hom) (P : D B S hS X)
    {E : D B S hS X} (hE : IsZero ((pull v).obj E)) :
    IsZero ((pull v).obj (sheafHomObj P E)) := by
  have := isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale v hv P E
  refine IsZero.of_iso ?_ (asIso (smallEtaleDerivedPullbackSheafHomMap v P E))
  have := (tensorSheafHomAdj ((pull v).obj P)).right_adjoint_additive
  exact ((AlgebraicSpace.sheafHom V).obj (op ((pull v).obj P))).map_isZero hE

include hv hvqc hXqc hXqs in
/-- **Stacks 0A9C** (case (2)) for algebraic spaces: a map `α : P ⟶ E` with `P` pseudo-coherent
and `E ∈ D^+_qc(X)` vanishing on the open `V` is killed by `I ⊗^L P ⟶ 𝒪_X ⊗^L P ≅ P` for some
perfect `I` with a map `s : I ⟶ 𝒪_X` invertible on `V`. -/
theorem exists_annihilator {P E : D B S hS X} (hP : AlgebraicSpace.IsPseudoCoherent X P)
    (hE : DplusQc X E)
    (hEV : IsZero ((pull v).obj E)) (α : P ⟶ E) :
    ∃ (I : D B S hS X) (s : I ⟶ structureObj X), AlgebraicSpace.Perf X I ∧ IsIso ((pull v).map s) ∧
      ((tensor X).map s).app P ≫ (tensorLeftUnitor X).hom.app P ≫ α = 0 := by
  let adj := tensorSheafHomAdj P
  let R : D B S hS X := sheafHomObj P E
  have hRqc : AlgebraicSpace.Dqc X R := sheafHomObj_mem_Dqc_of_isPseudoCoherent hP hE
  have hRV : IsZero ((pull v).obj R) :=
    isZero_pull_sheafHomObj_of_isEtale v (isEtale_of_isOpenImmersion B S hS hv) P hEV
  let c : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2 :=
    ⟨structureObj X, Dqc_structureObj X⟩
  let Rq : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2 := ⟨R, hRqc⟩
  have hc : IsCompactObject.{u} c :=
    (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect X hXqc hXqs c).2 (isPerfect_unit X)
  let α' : structureObj X ⟶ R := adj.homEquiv _ _ ((tensorLeftUnitor X).hom.app P ≫ α)
  obtain ⟨c', s, hc', hs, hsα⟩ := exists_kill_open v hv hvqc hXqc hXqs hc
    (ObjectProperty.homMk α' : c ⟶ Rq) ((isZero_iff_isZero_obj _).2 hRV)
  let I : D B S hS X := c'.obj
  let sI : I ⟶ structureObj X := s.hom
  refine ⟨I, sI, (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect X hXqc hXqs c').1 hc',
    (ObjectProperty.isIso_hom_iff _).2 hs, ?_⟩
  have h0 : sI ≫ α' = 0 := congrArg (fun f ↦ f.hom) hsα
  have h1 := adj.homEquiv_naturality_left_symm sI α'
  rw [h0, Equiv.symm_apply_apply] at h1
  have h2 : (adj.homEquiv _ _).symm (0 : I ⟶ R) = 0 := by
    have := adj.right_adjoint_additive
    have := adj.left_adjoint_additive
    rw [Adjunction.homEquiv_counit]
    have h3 : ((tensor X).flip.obj P).map (0 : I ⟶ R) = 0 := Functor.map_zero _ _ _
    rw [h3, zero_comp]
  rw [h2] at h1
  exact h1.symm

end FourierMukai.Duality

#print axioms FourierMukai.Duality.exists_annihilator
