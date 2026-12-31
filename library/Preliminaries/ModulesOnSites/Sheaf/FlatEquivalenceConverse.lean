/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatEquivalenceConverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Henselian
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Preliminaries.CommutativeAlgebra.Category.Ring.Epi.Cardinality
public import Preliminaries.ModulesOnSites.Colimits
public import Preliminaries.ModulesOnSites.Sheaf.FlatRelations
public import Preliminaries.ModulesOnSites.Sheaf.SheafFlatCover

/-!
# The equational criterion for flatness of a sheaf of modules

Let `F` be a sheaf of modules on a ringed site.

## Main results

* `DCAG.SheafOfModules.isFlat_of_hasLocalSingleRelationFactorizations_freeUniverse`: if every
  relation between sections of `F` factors locally through a finite free module, then `F` is flat.

## References

* [Stacks Project, Lemma 18.28.14 (Tag 08FC)](https://stacks.math.columbia.edu/tag/08FC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct
open AlgebraicGeometry.SheafOfModules.PresheafOfModules (tensorMap)

universe w v u

namespace DCAG.SheafOfModules

section Algebra

/-- An element of `M ⊗[R] H` that `f ⊗ id` kills is a sum `∑ᵢ zᵢ ⊗ sᵢ` such that the `sᵢ` satisfy
finitely many relations, and any factorization of the `sᵢ` that annihilates these relations makes
the sum vanish. -/
lemma exists_relationData_of_rTensor_eq_zero {R M N H : Type w} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup H] [Module R H] (f : M →ₗ[R] N)
    (x : M ⊗[R] H) (hx : LinearMap.rTensor H f x = 0) :
    ∃ (n m : ℕ) (s : Fin n → H) (z : Fin n → M) (A : Fin n → Fin m → R) (t : Fin m → N),
      x = ∑ i, z i ⊗ₜ[R] s i ∧ (∀ k, ∑ i, A i k • s i = 0) ∧
        (∀ i, f (z i) = ∑ k, A i k • t k) := by
  classical
  obtain ⟨g, hg⟩ := TensorProduct.exists_finsupp_right x
  let q : H →₀ N := g.mapRange f (map_zero f)
  have hq : q.sum (fun s z => z ⊗ₜ[R] s) = 0 := by
    rw [hg, Finsupp.sum, map_sum] at hx
    dsimp only [q]
    rw [Finsupp.sum_mapRange_index (by intros; simp)]
    simpa only [Finsupp.sum, LinearMap.rTensor_tmul] using hx
  obtain ⟨m, t, a, ha, hrel⟩ := equationalCriterion_infinitary R (id : H → H) (by simp) q hq
  let S := g.support ∪ Finset.univ.biUnion (fun k => (a k).support)
  have hgS : g.support ⊆ S := Finset.subset_union_left
  have haS (k : Fin m) : (a k).support ⊆ S := fun s hs =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hs⟩)
  let e : Fin S.card ≃ S := S.equivFin.symm
  refine ⟨S.card, m, fun i => (e i).val, fun i => g (e i).val, fun i k => a k (e i).val, t,
    ?_, ?_, fun i => ha (e i).val⟩
  · rw [hg, g.sum_of_support_subset hgS _ (by intros; simp)]
    rw [e.sum_comp (fun j : S => g j.val ⊗ₜ[R] j.val)]
    exact (Finset.sum_attach S _).symm
  · intro k
    rw [e.sum_comp (fun j : S => a k j.val • j.val)]
    change (∑ j ∈ S.attach, a k j.val • j.val) = 0
    rw [Finset.sum_attach S (fun j : H => a k j • j)]
    have h := hrel k
    rwa [Finsupp.linearCombination_apply, (a k).sum_of_support_subset (haS k) _
      (by intros; simp)] at h

end Algebra

section Presheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Tensoring on the right by a presheaf of modules is an additive functor. -/
lemma additive_tensorRight {O : Cᵒᵖ ⥤ CommRingCat.{w}}
    (F : PresheafOfModules.{w} (ringPresheaf O)) :
    (presheafTensorRight.{v, u, w, w, w} F).Additive where
  map_add {P Q f g} := by
    ext U : 1
    exact ModuleCat.hom_ext (TensorProduct.ext' fun x y => TensorProduct.add_tmul _ _ _)

variable {O : Cᵒᵖ ⥤ CommRingCat.{w}} {N : PresheafOfModules.{w} (ringPresheaf O)}

/-- Let the finite families of relations between sections of `N` factor locally through finite free
modules, and let `f : G ⟶ H` be injective on sections. Then a section of `G ⊗ N` that `f ⊗ id` kills
vanishes locally. -/
lemma equalizerSieve_tensor_mem_of_localFiniteRelationFactorizations
    (hN : ∀ (U : C) (m n : ℕ) (A : Fin n → Fin m → (ringPresheaf O).obj (op U))
      (s : Fin n → N.obj (op U)), (∀ j : Fin m, ∑ i : Fin n, A i j • s i = 0) →
      ∃ S : Sieve U, S ∈ J U ∧ ∀ {V : C} (f : V ⟶ U), S f →
        ∃ (l : ℕ) (t : Fin l → N.obj (op V))
          (B : Fin l → Fin n → (ringPresheaf O).obj (op V)),
          (∀ i : Fin n, (N.map f.op).hom (s i) = ∑ k : Fin l, B k i • t k) ∧
          (∀ k : Fin l, ∀ j : Fin m,
            ∑ i : Fin n, B k i * ((ringPresheaf O).map f.op).hom (A i j) = 0))
    {G H : PresheafOfModules.{w} (ringPresheaf O)} (f : G ⟶ H)
    (hf : ∀ V, Function.Injective (f.app V)) (U : C)
    (x : G.obj (op U) ⊗[(ringPresheaf O).obj (op U)] N.obj (op U))
    (hx : LinearMap.rTensor (N.obj (op U)) (f.app (op U)).hom x = 0) :
    Presheaf.equalizerSieve (F := (presheafTensorObj G N).presheaf) x 0 ∈ J U := by
  classical
  obtain ⟨n, m, s, z, A, t, hx, hA, hz⟩ := exists_relationData_of_rTensor_eq_zero _ x hx
  obtain ⟨S, hS, hfac⟩ := hN U m n A s hA
  refine J.superset_covering (fun V g hg ↦ ?_) hS
  obtain ⟨l, u, B, hs, hB⟩ := hfac g hg
  let z' : Fin n → G.obj (op V) := fun i => G.map g.op (z i)
  let t' : Fin m → H.obj (op V) := fun j => H.map g.op (t j)
  have hmap (i : Fin n) : (f.app (op V)).hom (z' i) =
      ∑ j, ((ringPresheaf O).map g.op).hom (A i j) • t' j := by
    have h1 : (f.app (op V)).hom (z' i) = (H.map g.op).hom ((f.app (op U)).hom (z i)) :=
      PresheafOfModules.naturality_apply f g.op (z i)
    rw [h1, hz i, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ H.map_smul g.op (A i j) (t j)
  have hzero (k : Fin l) : ∑ i, B k i • z' i = 0 := by
    refine hf (op V) ?_
    rw [map_zero, map_sum]
    have step (i : Fin n) : (f.app (op V)).hom (B k i • z' i) =
        ∑ j, (B k i * ((ringPresheaf O).map g.op).hom (A i j)) • t' j := by
      rw [map_smul, hmap i, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _
    rw [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ step i, Finset.sum_comm]
    simp only [← Finset.sum_smul, hB k, zero_smul, Finset.sum_const_zero]
  change tensorMap G N g.op x = tensorMap G N g.op 0
  rw [hx, map_zero, map_sum]
  change (∑ i, z' i ⊗ₜ[(ringPresheaf O).obj (op V)] (show N.obj (op V) from N.map g.op (s i))) = 0
  simp only [hs, TensorProduct.tmul_sum]
  show (∑ i, ∑ k, z' i ⊗ₜ[(ringPresheaf O).obj (op V)] (B k i • u k)) = 0
  simp only [← TensorProduct.smul_tmul]
  rw [Finset.sum_comm]
  simp only [← TensorProduct.sum_tmul, hzero, TensorProduct.zero_tmul, Finset.sum_const_zero]

/-- If the finite families of relations between sections of `N` factor locally through finite free
modules, then the tensor product with `N` takes morphisms that are injective on sections to locally
injective ones. -/
lemma isLocallyInjective_tensorRight_map_of_localFiniteRelationFactorizations
    (hN : ∀ (U : C) (m n : ℕ) (A : Fin n → Fin m → (ringPresheaf O).obj (op U))
      (s : Fin n → N.obj (op U)), (∀ j : Fin m, ∑ i : Fin n, A i j • s i = 0) →
      ∃ S : Sieve U, S ∈ J U ∧ ∀ {V : C} (f : V ⟶ U), S f →
        ∃ (l : ℕ) (t : Fin l → N.obj (op V))
          (B : Fin l → Fin n → (ringPresheaf O).obj (op V)),
          (∀ i : Fin n, (N.map f.op).hom (s i) = ∑ k : Fin l, B k i • t k) ∧
          (∀ k : Fin l, ∀ j : Fin m,
            ∑ i : Fin n, B k i * ((ringPresheaf O).map f.op).hom (A i j) = 0))
    {G H : PresheafOfModules.{w} (ringPresheaf O)} (f : G ⟶ H)
    (hf : ∀ V, Function.Injective (f.app V)) :
    Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf (ringPresheaf O)).map
      ((presheafTensorRight N).map f)) := by
  constructor
  intro U x y hxy
  let x' : G.obj U ⊗[(ringPresheaf O).obj U] N.obj U := x
  let y' : G.obj U ⊗[(ringPresheaf O).obj U] N.obj U := y
  have hzero : LinearMap.rTensor (N.obj U) (f.app U).hom (x' - y') = 0 := by
    rwa [map_sub, sub_eq_zero]
  have h := equalizerSieve_tensor_mem_of_localFiniteRelationFactorizations hN f hf U.unop
    (x' - y') hzero
  apply J.superset_covering _ h
  intro V g hg
  have hg' : (tensorMap G N g.op).hom (x' - y') =
      (tensorMap G N g.op).hom 0 := hg
  rwa [map_sub, map_zero, sub_eq_zero] at hg'

end Presheaf

section Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  {R : Sheaf J RingCat.{w}}

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- Sheafification carries a locally injective morphism of presheaves of modules to a monomorphism.
-/
lemma mono_shf_map_of_isLocallyInjective {P Q : PresheafOfModules.{w} R.obj} (f : P ⟶ Q)
    [Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf R.obj).map f)] :
    Mono ((PresheafOfModules.sheafification (R := R) (𝟙 R.obj)).map f) := by
  have h : Sheaf.IsLocallyInjective ((presheafToSheaf J AddCommGrpCat.{w}).map
      ((PresheafOfModules.toPresheaf R.obj).map f)) :=
    (Presheaf.isLocallyInjective_presheafToSheaf_map_iff J _).mpr inferInstance
  have hinj := (Sheaf.isLocallyInjective_iff_injective _).mp h
  constructor
  intro A a b hab
  ext U x
  exact hinj U (congrArg (fun k => k.val.app U x) hab)

variable (O : Sheaf J CommRingCat.{w})

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- The sheafification of a locally injective morphism of presheaves of modules is a monomorphism,
for the sheafification used in the tensor product of sheaves. -/
private lemma mono_sheafification_map_of_isLocallyInjective
    {P Q : PresheafOfModules.{w} (Tensor.ringSheaf O).obj} (f : P ⟶ Q)
    [Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf (Tensor.ringSheaf O).obj).map f)] :
    Mono ((Tensor.sheafification O).map f) := by
  have := mono_shf_map_of_isLocallyInjective f
  rw [← NatIso.naturality_1 (Tensor.sheafificationIso O) f]
  infer_instance

/-- A sheaf of modules is flat if every relation `∑ᵢ aᵢ • sᵢ = 0` between its sections factors
locally through a finite free module. -/
@[stacks 08FC "part (2) implies part (1)"]
theorem isFlat_of_hasLocalSingleRelationFactorizations_freeUniverse
    (F : _root_.SheafOfModules.{w} (commRingSheafToRingSheaf O))
    (hF : HasLocalSingleRelationFactorizations O F) :
    AlgebraicGeometry.SheafOfModules.IsFlat F := by
  let T : PresheafOfModules.{w} (commRingSheafToRingSheaf O).obj ⥤
      PresheafOfModules.{w} (commRingSheafToRingSheaf O).obj :=
    presheafTensorRight.{v, u, w, w, w} (O := O.obj) F.val
  let S := Tensor.sheafification.{_, _, _, w} O
  let L : _root_.SheafOfModules.{w} (commRingSheafToRingSheaf O) ⥤
      _root_.SheafOfModules.{w} (commRingSheafToRingSheaf O) :=
    _root_.SheafOfModules.forget (commRingSheafToRingSheaf O) ⋙ T ⋙ S
  let : T.Additive := additive_tensorRight (O := O.obj) F.val
  let adj := Tensor.sheafificationAdjunction.{_, _, _, w} O
  let : S.Additive := adj.left_adjoint_additive
  let : L.Additive := ⟨fun {_ _ f g} => (congrArg S.map (T.map_add (f := f.val) (g := g.val))).trans
    S.map_add⟩
  let : PreservesFiniteColimits L := preservesFiniteColimits_sheafTensorRight O F
  let : L.PreservesMonomorphisms := by
    refine ⟨fun {G H} f hf ↦ ?_⟩
    have hf' (V : Cᵒᵖ) : Function.Injective (f.val.app V) :=
      have : Mono ((_root_.SheafOfModules.forget (commRingSheafToRingSheaf O)).map f) :=
        inferInstance
      PresheafOfModules.injective_of_mono
        ((_root_.SheafOfModules.forget (commRingSheafToRingSheaf O)).map f) V
    have : Presheaf.IsLocallyInjective J
        ((PresheafOfModules.toPresheaf (Tensor.ringSheaf O).obj).map (T.map f.val)) :=
      isLocallyInjective_tensorRight_map_of_localFiniteRelationFactorizations
        ((hasLocalSingleRelationFactorizations_iff_finite O F).mp hF) f.val hf'
    exact mono_sheafification_map_of_isLocallyInjective O (T.map f.val)
  let : L.PreservesHomology := L.preservesHomology_of_preservesMonos_and_cokernels
  let : ∀ {G H : _root_.SheafOfModules.{w} (commRingSheafToRingSheaf O)} (f : G ⟶ H),
      PreservesLimit (parallelPair f 0) L := fun f =>
    Functor.PreservesHomology.preservesKernel L f
  exact (exactFunctor_iff L).mpr ⟨L.preservesFiniteLimits_of_preservesKernels, inferInstance⟩

end Sheaf

end DCAG.SheafOfModules
