/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/PerfectCoextension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Preliminaries.CommutativeAlgebra.Coherent.Basic
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDualityRing.Ext
public import Preliminaries.MoreOnAlgebra.Perfect.Duality.TensorHom
public import Preliminaries.MoreOnAlgebra.Perfect.LargeUniverse
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Tensor

/-!
# Derived Hom out of a perfect algebra

Let `P → A` be a homomorphism of Noetherian rings such that `A` is perfect as a `P`-module.  Then
`RHom_P(A, -)` takes `D⁻(P)` into `D⁻(A)` and `D⁻_Coh(P)` into `D⁻_Coh(A)`.  This is the step on the
quotient of a polynomial algebra in the proof of [Stacks, Tag 0BZK], part (2).

## Main results

* `Dualizing.derivedCoextendScalars_mem_minus`: `RHom_P(A, K)` is bounded above if `K` is.
* `Dualizing.derivedCoextendScalars_finiteCohomology`: the cohomology of `RHom_P(A, K)` is finite if
  that of `K` is and `K` is bounded above.

## Implementation notes

The ring `A` is taken as `ULift A`, a `P`-module in the universe `max v u`, in degree zero.

## References

* [Stacks Project, Tag 0BZK](https://stacks.math.columbia.edu/tag/0BZK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace Dualizing

noncomputable section

attribute [local instance] HasDerivedCategory.standard

universe u v

/-- Over a Noetherian ring, a bounded-above complex with finite cohomology modules is
pseudo-coherent. -/
private lemma isPseudoCoherent_of_minus_finiteCohomology
    {P : Type u} [CommRing P] [IsNoetherianRing P]
    (K : DerivedCategory (ModuleCat.{max v u} P))
    (hK : (DerivedCategory.TStructure.t (C := ModuleCat.{max v u} P)).minus K)
    (hKcoh : ∀ i : ℤ, Module.Finite P
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} P) i).obj K)) :
    DCAG.PseudoCoherence.IsPseudoCoherent K := by
  have hbound : ∃ b : ℤ, ∀ i : ℤ, b < i →
      CategoryTheory.Limits.IsZero
        ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} P) i).obj K) := by
    obtain ⟨N, hN⟩ := (DerivedCategory.minus_iff K).mp hK
    exact ⟨N - 1, fun i hi ↦ hN i (by lia)⟩
  exact (DCAG.PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology
    K 0 (ULift.{v} P)).2.1.2 ⟨hbound, hKcoh⟩

/-- The `P`-linear structure on the category of modules over `ULift P`. -/
private abbrev linearULiftModules (P : Type u) [CommRing P] :
    Linear P (ModuleCat.{max u v} (ULift.{v} P)) :=
  let ρ : P →+* ULift.{v} P := ULift.ringEquiv.symm.toRingHom
  { homModule := fun X Y ↦ Module.compHom (X ⟶ Y) ρ
    smul_comp := by
      intro X Y Z r f g
      change (ρ r • f) ≫ g = ρ r • (f ≫ g)
      exact Linear.smul_comp _ _ _ _ _ _
    comp_smul := by
      intro X Y Z f r g
      change f ≫ (ρ r • g) = ρ r • (f ≫ g)
      exact Linear.comp_smul _ _ _ _ _ _ }

/-- A finite module over `ULift P` is finite over `P`. -/
private lemma finite_of_finite_uLift {P : Type u} [CommRing P] (H : Type*) [AddCommGroup H]
    [Module (ULift.{v} P) H] (h : Module.Finite (ULift.{v} P) H) :
    letI : Module P H := Module.compHom H (ULift.ringEquiv.symm.toRingHom : P →+* ULift.{v} P)
    Module.Finite P H := by
  let ρ : P →+* ULift.{v} P := ULift.ringEquiv.symm.toRingHom
  let σ : ULift.{v} P →+* P := ULift.ringEquiv.toRingHom
  let : Module P H := Module.compHom H ρ
  let f : H →ₛₗ[σ] H :=
    { toFun := id
      map_add' := by
        intro x y
        rfl
      map_smul' := by
        intro r x
        change r • x = ρ (σ r) • x
        simp [ρ, σ] }
  exact Module.Finite.of_surjective (R := ULift.{v} P) (M := H) (P := H) (σ := σ) f
    (fun x ↦ ⟨x, rfl⟩)

/-- Finiteness of a module of morphisms descends along the equivalence of derived categories given
by `P ≃+* ULift P`. -/
private lemma finite_hom_of_scalarLift
    {P : Type u} [CommRing P]
    (X Y : DerivedCategory (ModuleCat.{max v u} P))
    (hfin : Module.Finite (ULift.{v} P)
      (((DCAG.TorAmplitude.scalarLift.{u, v} (R := P)).mapDerivedCategory.obj X) ⟶
        ((DCAG.TorAmplitude.scalarLift.{u, v} (R := P)).mapDerivedCategory.obj Y))) :
    Module.Finite P (X ⟶ Y) := by
  let : Linear P (ModuleCat.{max u v} (ULift.{v} P)) := linearULiftModules.{u, v} P
  let F₀ := DCAG.TorAmplitude.scalarLift.{u, v} (R := P)
  let : F₀.Linear P := by
    constructor
    intro X Y f r
    apply ModuleCat.hom_ext
    ext x
    rfl
  let F := F₀.mapDerivedCategory
  let : F.IsEquivalence := inferInstance
  let : Linear P (DerivedCategory (ModuleCat.{max u v} (ULift.{v} P))) := inferInstance
  let : F.Linear P := inferInstance
  let H := F.obj X ⟶ F.obj Y
  let : Module (ULift.{v} P) H := inferInstance
  let : Module P H := Module.compHom H (ULift.ringEquiv.symm.toRingHom : P →+* ULift.{v} P)
  have : Module.Finite P H := finite_of_finite_uLift H hfin
  let l : (X ⟶ Y) →ₗ[P] H :=
    { toFun := F.map
      map_add' := by
        intro f g
        exact F.map_add
      map_smul' := by
        intro r f
        exact Functor.Linear.map_smul (F := F) f r }
  exact Module.Finite.equiv (LinearEquiv.ofBijective l ⟨F.map_injective, F.map_surjective⟩).symm

/-- The derived tensor product agrees with the tensor functor of a derived Hom datum. -/
private lemma derivedTensorProduct_iso_derivedHomData_tensor
    {R : Type u} [CommRing R] [HasDerivedCategory.{u + 1} (ModuleCat.{u} R)]
    (d : DCAG.DerivedHom.DerivedHomData R)
    (K L : DerivedCategory (ModuleCat.{u} R))
    (P Q : CochainComplex (ModuleCat.{u} R) ℤ)
    (eP : K ≅ DerivedCategory.Q.obj P) (eQ : L ≅ DerivedCategory.Q.obj Q)
    (hQ : Q.KFlat) :
    Nonempty ((CochainComplex.DerivedTensor.derivedTensorProduct.{u, u} L).obj K ≅
      d.tensor.obj (K, L)) := by
  have eQ' : DerivedCategory.Qh.obj
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj Q) ≅ L :=
    (DerivedCategory.quotientCompQhIso _).app Q ≪≫ eQ.symm
  obtain ⟨e⟩ := (CochainComplex.DerivedTensor.derivedTensorProduct_iso_lift_of_kFlat_resolution
    L Q Q (𝟙 Q) hQ eQ').1
  exact ⟨(CochainComplex.DerivedTensor.derivedTensorProduct.{u, u} L).mapIso
      (eP ≪≫ ((DerivedCategory.quotientCompQhIso _).app P).symm) ≪≫
    e.app ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj P) ≪≫
    (DerivedCategory.quotientCompQhIso _).app (HomologicalComplex.tensorObj P Q) ≪≫
    (d.tensorIso P Q hQ).symm ≪≫ (d.tensor.mapIso (eP.prod eQ)).symm⟩

/-- A scalar multiple of the identity commutes with every morphism in a linear category. -/
private lemma smul_id_comp_comm {R : Type u} [CommRing R] {C : Type*} [Category C] [Preadditive C]
    [Linear R C] {X Y : C} (r : R) (e : X ⟶ Y) : (r • 𝟙 X) ≫ e = e ≫ (r • 𝟙 Y) := by
  rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id]

/-- The tensor functor of a derived Hom datum sends a scalar multiple of the identity in its second
argument to that multiple of the identity, for the classes of two complexes, the second K-flat. -/
private lemma derivedHomData_tensor_map_smul_right_Q_obj
    {R : Type u} [CommRing R] [HasDerivedCategory.{u + 1} (ModuleCat.{u} R)]
    (d : DCAG.DerivedHom.DerivedHomData R)
    (P Q : CochainComplex (ModuleCat.{u} R) ℤ) (hQ : Q.KFlat) (r : R) :
    d.tensor.map (𝟙 (DerivedCategory.Q.obj P), r • (𝟙 (DerivedCategory.Q.obj Q))) =
      r • 𝟙 (d.tensor.obj (DerivedCategory.Q.obj P, DerivedCategory.Q.obj Q)) := by
  have h := d.tensorIso_naturality (𝟙 P) (r • (𝟙 Q)) hQ hQ
  have ht : HomologicalComplex.tensorHom (𝟙 P) (r • (𝟙 Q)) =
      r • 𝟙 (HomologicalComplex.tensorObj P Q) := by
    ext1 n
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j hij
    simp [HomologicalComplex.ι_mapBifunctorMap]
  simp only [Functor.map_smul] at h
  have hpid : DerivedCategory.Q.map (𝟙 P) = 𝟙 (DerivedCategory.Q.obj P) :=
    DerivedCategory.Q.map_id _
  have hqid : DerivedCategory.Q.map (𝟙 Q) = 𝟙 (DerivedCategory.Q.obj Q) :=
    DerivedCategory.Q.map_id _
  rw [hpid, hqid] at h
  apply (cancel_mono (d.tensorIso P Q hQ).hom).1
  calc
    _ = (d.tensorIso P Q hQ).hom ≫
        DerivedCategory.Q.map (HomologicalComplex.tensorHom (𝟙 P) (r • (𝟙 Q))) := h
    _ = (r • (𝟙 (d.tensor.obj (DerivedCategory.Q.obj P, DerivedCategory.Q.obj Q)))) ≫
        (d.tensorIso P Q hQ).hom := by
      have hid : DerivedCategory.Q.map (𝟙 (HomologicalComplex.tensorObj P Q)) =
          𝟙 (DerivedCategory.Q.obj (HomologicalComplex.tensorObj P Q)) :=
        DerivedCategory.Q.map_id _
      rw [ht, Functor.map_smul, hid]
      exact (smul_id_comp_comm r _).symm

/-- The tensor functor of a derived Hom datum sends a scalar multiple of the identity in its
second argument to the same scalar multiple of the identity. -/
private lemma derivedHomData_tensor_map_smul_right
    {R : Type u} [CommRing R] [HasDerivedCategory.{u + 1} (ModuleCat.{u} R)]
    (d : DCAG.DerivedHom.DerivedHomData R)
    (K L : DerivedCategory (ModuleCat.{u} R)) (r : R) :
    d.tensor.map (𝟙 K, r • (𝟙 L)) = r • 𝟙 (d.tensor.obj (K, L)) := by
  let K₀ := DerivedCategory.Q.objPreimage K
  obtain ⟨P, p, hP, _, hp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution K₀
  have eK : DerivedCategory.Q.obj P ≅ K :=
    asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso K
  let L₀ := DerivedCategory.Q.objPreimage L
  obtain ⟨Q, q, hQ, _, hq, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution L₀
  have eL : DerivedCategory.Q.obj Q ≅ L :=
    asIso (DerivedCategory.Q.map q) ≪≫ DerivedCategory.Q.objObjPreimageIso L
  let eT := d.tensor.mapIso (eK.prod eL)
  have hcomm : d.tensor.map (𝟙 (DerivedCategory.Q.obj P), r • (𝟙 (DerivedCategory.Q.obj Q))) ≫
      eT.hom = eT.hom ≫ d.tensor.map (𝟙 K, r • (𝟙 L)) := by
    dsimp [eT]
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    simp [Linear.smul_comp, Linear.comp_smul]
  rw [derivedHomData_tensor_map_smul_right_Q_obj d P Q hQ r, smul_id_comp_comm] at hcomm
  exact ((cancel_epi eT.hom).1 hcomm).symm

/-- The tensor functor of a derived Hom datum sends a scalar multiple of the identity in its
first argument to the same scalar multiple of the identity. -/
private lemma derivedHomData_tensor_map_smul_left
    {R : Type u} [CommRing R] [HasDerivedCategory.{u + 1} (ModuleCat.{u} R)]
    (d : DCAG.DerivedHom.DerivedHomData R)
    (K L : DerivedCategory (ModuleCat.{u} R)) (r : R) :
    d.tensor.map (r • (𝟙 K), 𝟙 L) = r • 𝟙 (d.tensor.obj (K, L)) := by
  have h := d.tensorSwap_naturality (r • (𝟙 K)) (𝟙 L)
  rw [derivedHomData_tensor_map_smul_right d L K r, ← smul_id_comp_comm] at h
  exact (cancel_mono (d.tensorSwap K L).hom).1 h

/-- The homology functors on the derived category send a scalar multiple of the identity to that
multiple of the identity. -/
private lemma derivedHomologyFunctor_map_smul_id
    {R : Type u} [CommRing R] [HasDerivedCategory.{u + 1} (ModuleCat.{u} R)]
    (i : ℤ) (K : DerivedCategory (ModuleCat.{u} R)) (r : R) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).map (r • 𝟙 K) =
      r • 𝟙 ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj K) := by
  have := DerivedCategory.homologyFunctor_linear (C := ModuleCat.{u} R) R i
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]

/-- A scalar multiple of the identity of a module acts as that scalar. -/
private lemma smul_id_apply {R : Type u} [CommRing R] (M : ModuleCat.{v} R) (r : R) (x : M) :
    (r • 𝟙 M : M ⟶ M) x = r • x :=
  rfl

/-- Over a Noetherian ring, the cohomology in degree zero of the derived tensor product of two
pseudo-coherent complexes is finite. -/
private lemma finite_homology_tensor {P : Type u} [CommRing P] [IsNoetherianRing P]
    (K L : DerivedCategory (ModuleCat.{max v u} (ULift.{v} P)))
    (hK : DCAG.PseudoCoherence.IsPseudoCoherent K)
    (hL : DCAG.PseudoCoherence.IsPseudoCoherent L) :
    Module.Finite (ULift.{v} P)
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} (ULift.{v} P)) 0).obj
        ((DCAG.Perfect.derivedHomData.{u, v} (R := P)).tensor.obj (K, L))) := by
  let D := DCAG.Perfect.derivedHomData.{u, v} (R := P)
  have : IsNoetherianRing (ULift.{v} P) :=
    isNoetherianRing_of_ringEquiv P (ULift.ringEquiv : ULift.{v} P ≃+* P).symm
  obtain ⟨Q, q, hQ, _, hq, _⟩ :=
    CochainComplex.KFlat.exists_kFlat_resolution (DerivedCategory.Q.objPreimage L)
  have : IsIso (DerivedCategory.Q.map q) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ q).2 hq
  have eQ : L ≅ DerivedCategory.Q.obj Q :=
    (DerivedCategory.Q.objObjPreimageIso L).symm ≪≫ (asIso (DerivedCategory.Q.map q)).symm
  obtain ⟨eT⟩ := derivedTensorProduct_iso_derivedHomData_tensor.{max u v}
    D K L (DerivedCategory.Q.objPreimage K) Q (DerivedCategory.Q.objObjPreimageIso K).symm eQ hQ
  have hTensor : DCAG.PseudoCoherence.IsPseudoCoherent
      ((CochainComplex.DerivedTensor.derivedTensorProduct.{max u v, max u v} L).obj K) :=
    (DCAG.PseudoCoherence.pseudoCoherent_derivedTensorProduct_largeUniverse.{max u v, max u v}
      (R := ULift.{v} P) K L).2 hK hL
  let H := DerivedCategory.homologyFunctor (ModuleCat.{max v u} (ULift.{v} P)) 0
  have : Module.Finite (ULift.{v} P)
      (H.obj ((CochainComplex.DerivedTensor.derivedTensorProduct.{max u v, max u v} L).obj K)) :=
    ((DCAG.PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology
      ((CochainComplex.DerivedTensor.derivedTensorProduct.{max u v, max u v} L).obj K) 0
        (ULift.{0} (ULift.{v} P))).2.1.1 hTensor).2 0
  exact Module.Finite.equiv (CategoryTheory.Iso.toLinearEquiv (H.mapIso eT))

/-- For a perfect complex `X` with derived dual `Xᵛ`, the module of morphisms `X ⟶ Y` is
`H⁰(Y ⊗^L Xᵛ)`. -/
private lemma nonempty_homology_tensor_derivedDual_linearEquiv {P : Type u} [CommRing P]
    (X Y : DerivedCategory (ModuleCat.{max v u} (ULift.{v} P))) (hX : DCAG.Perfect.IsPerfect X) :
    Nonempty (((DerivedCategory.homologyFunctor (ModuleCat.{max v u} (ULift.{v} P)) 0).obj
        ((DCAG.Perfect.derivedHomData.{u, v} (R := P)).tensor.obj
          (Y, DCAG.Perfect.derivedDual.{u, v} X)) : Type (max u v)) ≃ₗ[ULift.{v} P] (X ⟶ Y)) := by
  let D := DCAG.Perfect.derivedHomData.{u, v} (R := P)
  let DX := DCAG.Perfect.derivedDual.{u, v} X
  let H := DerivedCategory.homologyFunctor (ModuleCat.{max v u} (ULift.{v} P)) 0
  obtain ⟨eExt, hExtNat⟩ :=
    (DCAG.Perfect.isPerfect_derivedDual_and_naturalIsos X hX).exists_extZeroEquiv
  let source := (H.obj (D.tensor.obj (Y, DX)) : Type (max u v))
  let eAdd : source ≃+ (X ⟶ Y) := eExt Y
  let l : source →ₗ[ULift.{v} P] (X ⟶ Y) :=
    { toFun := eAdd
      map_add' := eAdd.map_add
      map_smul' := by
        intro r a
        have hm := hExtNat (r • (𝟙 Y)) a
        have hmap : H.map (D.tensor.map (r • (𝟙 Y), 𝟙 DX)) a = r • a := by
          rw [derivedHomData_tensor_map_smul_left D Y DX r, derivedHomologyFunctor_map_smul_id,
            smul_id_apply]
        rw [hmap] at hm
        simpa [Linear.comp_smul] using hm }
  exact ⟨LinearEquiv.ofBijective l ⟨eAdd.injective, eAdd.surjective⟩⟩

/-- Over a Noetherian ring, morphisms from a perfect complex to a pseudo-coherent complex form
a finite module. -/
private lemma finite_hom_of_perfect_pseudoCoherent
    {P : Type u} [CommRing P] [IsNoetherianRing P]
    (X Y : DerivedCategory (ModuleCat.{max v u} P))
    (hX : DCAG.Perfect.IsPerfect X)
    (hY : DCAG.PseudoCoherence.IsPseudoCoherent Y) :
    Module.Finite P (X ⟶ Y) := by
  let eRing : ULift.{v} P ≃+* P := ULift.ringEquiv
  let F := DCAG.TorAmplitude.scalarLift.{u, v} (R := P)
  let X' := F.mapDerivedCategory.obj X
  let Y' := F.mapDerivedCategory.obj Y
  have hX' : DCAG.Perfect.IsPerfect X' :=
    DCAG.Perfect.isPerfect_restrictScalars_ringEquiv eRing X hX
  have hY' : DCAG.PseudoCoherence.IsPseudoCoherent Y' :=
    (DCAG.PseudoCoherence.pseudoCoherent_iff_of_ringEquiv eRing Y).2.mp hY
  have hDX : DCAG.PseudoCoherence.IsPseudoCoherent (DCAG.Perfect.derivedDual.{u, v} X') :=
    DCAG.Perfect.isPseudoCoherent_of_isPerfect.{max u v, max u v} _
      (DCAG.Perfect.isPerfect_derivedDual_and_naturalIsos X' hX').dual_isPerfect
  have := finite_homology_tensor.{u, v} Y' (DCAG.Perfect.derivedDual.{u, v} X') hY' hDX
  obtain ⟨e⟩ := nonempty_homology_tensor_derivedDual_linearEquiv.{u, v} X' Y' hX'
  exact finite_hom_of_scalarLift X Y (Module.Finite.equiv e)

attribute [local instance] ModuleCat.liftedModuleMonoidalStruct
  ModuleCat.liftedModuleMonoidal ModuleCat.liftedModuleMonoidalPreadditive

/-- The tensor functor of a derived Hom datum adds upper bounds. -/
private lemma derivedHomData_tensor_isLE
    {R : Type u} [CommRing R] [HasDerivedCategory.{u + 1} (ModuleCat.{u} R)]
    (d : DCAG.DerivedHom.DerivedHomData R)
    (K L : DerivedCategory (ModuleCat.{u} R)) (a b : ℤ)
    [K.IsLE a] [L.IsLE b] :
    (d.tensor.obj (K, L)).IsLE (a + b) :=
  CochainComplex.DerivedTensor.isLE_of_kFlatComparison.{u, u}
    (d.tensor.obj (K, L)) K L a b
    fun P Q eP eQ _ hQ ↦ ⟨d.tensor.mapIso (eP.prod eQ) ≪≫ d.tensorIso P Q hQ⟩

/-- A pseudo-coherent complex is bounded above. -/
private lemma exists_isLE_of_isPseudoCoherent {R : Type u} [Ring R]
    (K : DerivedCategory (ModuleCat.{max v u} R))
    (hK : DCAG.PseudoCoherence.IsPseudoCoherent K) : ∃ a : ℤ, K.IsLE a := by
  obtain ⟨E, hE, ⟨e⟩⟩ := hK
  obtain ⟨a, ha⟩ := hE.upperBound
  have hEle : CochainComplex.IsLE E a := by
    rw [CochainComplex.isLE_iff]
    intro i hi
    let : CochainComplex.IsStrictlyLE E a := ha
    exact ShortComplex.exact_of_isZero_X₂ _ (E.isZero_of_isStrictlyLE a i hi)
  have : (DerivedCategory.Q.obj E).IsLE a := (DerivedCategory.isLE_Q_obj_iff E a).2 hEle
  exact ⟨a, DerivedCategory.TStructure.t.isLE_of_iso e a⟩

/-- If the derived dual of a perfect complex `X` lies in degrees `≤ a` and `Y` in degrees `≤ b`,
with `b + a < 0`, then every morphism `X ⟶ Y` is zero. -/
private lemma subsingleton_hom_of_isLE_derivedDual {P : Type u} [CommRing P]
    (X Y : DerivedCategory (ModuleCat.{max v u} (ULift.{v} P))) (hX : DCAG.Perfect.IsPerfect X)
    (a b : ℤ) [(DCAG.Perfect.derivedDual.{u, v} X).IsLE a] [Y.IsLE b] (h : b + a < 0) :
    Subsingleton (X ⟶ Y) := by
  let D := DCAG.Perfect.derivedHomData.{u, v} (R := P)
  let DX := DCAG.Perfect.derivedDual.{u, v} X
  have : (D.tensor.obj (Y, DX)).IsLE (b + a) := derivedHomData_tensor_isLE D Y DX b a
  have := ModuleCat.isZero_iff_subsingleton.mp
    (DerivedCategory.isZero_of_isLE (D.tensor.obj (Y, DX)) (b + a) 0 h)
  obtain ⟨e⟩ := nonempty_homology_tensor_derivedDual_linearEquiv.{u, v} X Y hX
  exact e.symm.toEquiv.subsingleton

/-- For a perfect complex `X` there is `a` such that `Ext^i(X, K) = 0` for `K` in degrees `≤ b` and
`i > a + b`. -/
private lemma exists_subsingleton_ext_of_isPerfect {P : Type u} [CommRing P]
    (X : DerivedCategory (ModuleCat.{max v u} P)) (hX : DCAG.Perfect.IsPerfect X) :
    ∃ a : ℤ, ∀ (K : DerivedCategory (ModuleCat.{max v u} P)) (b : ℤ), K.IsLE b →
      ∀ i : ℤ, a + b < i → Subsingleton (DerivedCategory.Ext X K i) := by
  let F := DCAG.TorAmplitude.scalarLift.{u, v} (R := P)
  let Fd := F.mapDerivedCategory
  let X' := Fd.obj X
  have hX' : DCAG.Perfect.IsPerfect X' :=
    DCAG.Perfect.isPerfect_restrictScalars_ringEquiv (ULift.ringEquiv : ULift.{v} P ≃+* P) X hX
  obtain ⟨a, ha⟩ := exists_isLE_of_isPseudoCoherent.{max u v, max u v}
    (DCAG.Perfect.derivedDual.{u, v} X')
    (DCAG.Perfect.isPseudoCoherent_of_isPerfect.{max u v, max u v} _
      (DCAG.Perfect.isPerfect_derivedDual_and_naturalIsos X' hX').dual_isPerfect)
  refine ⟨a, fun K b hK i hi ↦ ?_⟩
  have hYle : (Fd.obj (K⟦i⟧)).IsLE (b - i) := by
    have : (K⟦i⟧).IsLE (b - i) := DerivedCategory.TStructure.t.isLE_shift K b i (b - i) (by lia)
    rw [DerivedCategory.isLE_iff]
    intro j hj
    exact (F.map_isZero (DerivedCategory.isZero_of_isLE (K⟦i⟧) (b - i) j hj)).of_iso
      ((DCAG.PseudoCoherence.mapDerivedCategoryHomologyIso F j).app (K⟦i⟧))
  have hHom : Subsingleton (X' ⟶ Fd.obj (K⟦i⟧)) :=
    subsingleton_hom_of_isLE_derivedDual.{u, v} X' _ hX' a (b - i) (by lia)
  have : Fd.Faithful := inferInstance
  exact ⟨fun x y ↦ Fd.map_injective (hHom.elim (Fd.map x) (Fd.map y))⟩

/-- Over a Noetherian ring, `Ext^i(X, K)` is finite for a perfect complex `X` and a bounded above
complex `K` with finite cohomology. -/
private lemma finite_ext_of_isPerfect {P : Type u} [CommRing P] [IsNoetherianRing P]
    (X K : DerivedCategory (ModuleCat.{max v u} P)) (hX : DCAG.Perfect.IsPerfect X)
    (hK : (DerivedCategory.TStructure.t (C := ModuleCat.{max v u} P)).minus K)
    (hKcoh : ∀ i : ℤ,
      Module.Finite P ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} P) i).obj K))
    (i : ℤ) : Module.Finite P (DerivedCategory.Ext X K i) := by
  have hminus : (DerivedCategory.TStructure.t (C := ModuleCat.{max v u} P)).minus (K⟦i⟧) :=
    (DerivedCategory.TStructure.t (C := ModuleCat.{max v u} P)).minus.le_shift i K hK
  have hcoh : ∀ j : ℤ, Module.Finite P
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} P) j).obj (K⟦i⟧)) := by
    intro j
    let eH := (DCAG.PseudoCoherence.homologyFunctorShiftIso i j).app K
    let : Module.Finite P
        ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} P) (i + j)).obj K) :=
      hKcoh (i + j)
    exact Module.Finite.equiv (CategoryTheory.Iso.toLinearEquiv eH).symm
  exact finite_hom_of_perfect_pseudoCoherent X (K⟦i⟧) hX
    (isPseudoCoherent_of_minus_finiteCohomology (K⟦i⟧) hminus hcoh)

/-- Perfectness of a module in degree zero, for the two constructions of its class in the derived
category. -/
private lemma isPerfect_singleFunctor_obj {P : Type u} [CommRing P] (M : ModuleCat.{max v u} P)
    (hM : DCAG.Perfect.IsPerfect
      (DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{max v u} P) 0).obj M))) :
    DCAG.Perfect.IsPerfect ((DerivedCategory.singleFunctor (ModuleCat.{max v u} P) 0).obj M) :=
  DCAG.Perfect.isPerfect_of_iso
    ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{max v u} P) 0).app M).symm hM

/-- The cohomology of `RHom_P(A, K)` as a `P`-module is `Ext_P(A, K)`. -/
private lemma nonempty_homology_derivedHom_linearEquiv_ext {P A : Type u} [CommRing P] [CommRing A]
    (f : P →+* A) (K : DerivedCategory (ModuleCat.{max v u} P)) (i : ℤ) :
    Nonempty (((ModuleCat.restrictScalars f).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) i).obj
          ((derivedHom.{u, v, u} f).obj K)) : Type (max v u)) ≃ₗ[P]
      DerivedCategory.Ext ((DerivedCategory.singleFunctor (ModuleCat.{max v u} P) 0).obj
        ((ModuleCat.restrictScalars f).obj (ModuleCat.of A (ULift.{v} A)))) K i) :=
  ⟨(derivedCoextendScalarsHomologyLinearEquivExt f (derivedHom.{u, v, u} f)
    ((coextendScalarsToDerivedCategory.{u, v} f).totalRightDerivedUnit
      DerivedCategory.Qh (HomotopyCategory.quasiIso (ModuleCat.{max v u} P) (.up ℤ)))).linearEquiv
    K i⟩

/-- **`RHom_P(A, -)` preserves `D⁻`** for an algebra `A` that is perfect as a `P`-module. -/
theorem derivedCoextendScalars_mem_minus
    {P A : Type u} [CommRing P] [CommRing A] (f : P →+* A)
    (hperfect : DCAG.Perfect.IsPerfect (DerivedCategory.Q.obj
      ((CochainComplex.singleFunctor (ModuleCat.{max v u} P) 0).obj
        ((ModuleCat.restrictScalars f).obj (ModuleCat.of A (ULift.{v} A))))))
    (K : DerivedCategory (ModuleCat.{max v u} P))
    (hK : (DerivedCategory.TStructure.t (C := ModuleCat.{max v u} P)).minus K) :
    (DerivedCategory.TStructure.t (C := ModuleCat.{max v u} A)).minus
      ((derivedHom.{u, v, u} f).obj K) := by
  obtain ⟨a, ha⟩ := exists_subsingleton_ext_of_isPerfect _
    (isPerfect_singleFunctor_obj.{u, v} _ hperfect)
  obtain ⟨b, hb⟩ := hK
  refine ⟨a + b, (DerivedCategory.isLE_iff _ (a + b)).2 fun i hi ↦ ?_⟩
  obtain ⟨e⟩ := nonempty_homology_derivedHom_linearEquiv_ext.{u, v} f K i
  have hzero : Subsingleton ((ModuleCat.restrictScalars f).obj
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) i).obj
        ((derivedHom.{u, v, u} f).obj K))) :=
    ⟨fun x y ↦ e.injective ((ha K b hb i hi).elim (e x) (e y))⟩
  exact ModuleCat.isZero_iff_subsingleton.mpr hzero

/-- **`RHom_P(A, -)` preserves `D⁻_Coh`** for a Noetherian ring `P` and an algebra `A` that is
perfect as a `P`-module: finiteness of the cohomology. -/
theorem derivedCoextendScalars_finiteCohomology
    {P A : Type u} [CommRing P] [CommRing A] [IsNoetherianRing P] (f : P →+* A)
    (hperfect : DCAG.Perfect.IsPerfect (DerivedCategory.Q.obj
      ((CochainComplex.singleFunctor (ModuleCat.{max v u} P) 0).obj
        ((ModuleCat.restrictScalars f).obj (ModuleCat.of A (ULift.{v} A))))))
    (K : DerivedCategory (ModuleCat.{max v u} P))
    (hK : (DerivedCategory.TStructure.t (C := ModuleCat.{max v u} P)).minus K)
    (hKcoh : ∀ i : ℤ,
      Module.Finite P ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} P) i).obj K)) :
    ∀ i : ℤ, Module.Finite A
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) i).obj
        ((derivedHom.{u, v, u} f).obj K)) := by
  intro i
  have : Module.Finite P (DerivedCategory.Ext _ K i) := finite_ext_of_isPerfect _ K
    (isPerfect_singleFunctor_obj.{u, v} _ hperfect) hK hKcoh i
  obtain ⟨e⟩ := nonempty_homology_derivedHom_linearEquiv_ext.{u, v} f K i
  let H := (DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) i).obj
    ((derivedHom.{u, v, u} f).obj K)
  have : Module.Finite P ((ModuleCat.restrictScalars f).obj H) := Module.Finite.equiv e.symm
  exact finite_of_restrictScalars_finite f H

end

end Dualizing
