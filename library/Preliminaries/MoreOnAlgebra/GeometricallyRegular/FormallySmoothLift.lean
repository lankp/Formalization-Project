/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyRegular/FormalSmoothness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.Topology.Algebra.LinearTopology
public import Preliminaries.MoreOnAlgebra.Topological
import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
import Preliminaries.MoreOnAlgebra.GeometricallyRegular.AdicLifting
import Preliminaries.MoreOnAlgebra.GeometricallyRegular.FormalSmoothness
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Lifting formally smooth complete local algebras

## Main results

* `exists_completeLocal_formallySmooth_lift`: a Noetherian complete local algebra over the residue
  field of a Noetherian complete local ring `A` which is formally smooth for the topology of the
  maximal ideal is the special fibre of such an algebra over `A`

## References

* [Stacks Project, Tag 07NR](https://stacks.math.columbia.edu/tag/07NR)
-/

public section

open IsLocalRing
open scoped TensorProduct

universe u v w

/-- Let `xs ++ zs` be a minimal system of generators of the maximal ideal of a regular local ring
`S`.  Then `S ⧸ (xs)` is regular, and its maximal ideal has as many generators less as `xs` has
elements. -/
private theorem spanFinrank_quotient_add_length {S : Type*} [CommRing S] [IsRegularLocalRing S]
    (xs zs : List S) (hgen : Ideal.ofList (xs ++ zs) = maximalIdeal S)
    (hlen : (xs ++ zs).length = (maximalIdeal S).spanFinrank) :
    ∃ (_ : IsRegularLocalRing (S ⧸ Ideal.ofList xs)),
      (maximalIdeal (S ⧸ Ideal.ofList xs)).spanFinrank + xs.length =
        (maximalIdeal S).spanFinrank := by
  have h :=
    ((IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
      S).1 (xs ++ zs) hgen hlen).2 xs.length (by simp)
  rw [List.take_left] at h
  have := h.1
  refine ⟨h.1, ?_⟩
  have hd := h.2
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal,
    ← IsRegularLocalRing.spanFinrank_maximalIdeal] at hd
  exact_mod_cast hd

/-- If `us` generates the maximal ideal of `S ⧸ (xs)`, then `xs ++ us` generates that of `S`. -/
@[ega "IV 19.7.3" "J + R = m"]
private theorem ofList_append_lift_eq_maximalIdeal {S : Type*} [CommRing S]
    [IsLocalRing S] (xs us : List S) [IsLocalRing (S ⧸ Ideal.ofList xs)]
    (hgen : Ideal.ofList (us.map (Ideal.Quotient.mk (Ideal.ofList xs))) =
      maximalIdeal (S ⧸ Ideal.ofList xs)) :
    Ideal.ofList (xs ++ us) = maximalIdeal S := by
  have : IsLocalHom (Ideal.Quotient.mk (Ideal.ofList xs)) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have h := congrArg (Ideal.comap (Ideal.Quotient.mk (Ideal.ofList xs))) hgen
  rw [← Ideal.map_ofList, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, IsLocalRing.maximalIdeal_comap] at h
  simpa [Ideal.ofList_append, sup_comm] using h

/-- Let `ts ++ zs` be a minimal system of generators of the maximal ideal of a regular local ring
`S`, and `q` a surjection from `S` onto a regular local ring which kills `ts`.  Then there is a
minimal system of generators `vs ++ (ts ++ ys)` such that `vs` and `ts` generate the kernel of `q`.
-/
private theorem exists_ofList_sup_eq_ker {S B : Type*} [CommRing S] [IsRegularLocalRing S]
    [CommRing B] [IsRegularLocalRing B] {q : S →+* B} (hq : Function.Surjective q) (ts zs : List S)
    (hgen : Ideal.ofList (ts ++ zs) = maximalIdeal S)
    (hlen : (ts ++ zs).length = (maximalIdeal S).spanFinrank)
    (hkill : Ideal.ofList ts ≤ RingHom.ker q) :
    ∃ vs ys : List S, Ideal.ofList (vs ++ (ts ++ ys)) = maximalIdeal S ∧
      (vs ++ (ts ++ ys)).length = (maximalIdeal S).spanFinrank ∧
      Ideal.ofList vs ⊔ Ideal.ofList ts = RingHom.ker q := by
  classical
  let I := Ideal.ofList ts
  obtain ⟨hF, hdim⟩ := spanFinrank_quotient_add_length ts zs hgen hlen
  let qF : (S ⧸ I) →+* B := Ideal.Quotient.lift I q hkill
  have hqF : Function.Surjective qF := Ideal.Quotient.lift_surjective_of_surjective I hkill hq
  have hreg : IsRegularLocalRing ((S ⧸ I) ⧸ RingHom.ker qF) :=
    IsRegularLocalRing.of_ringEquiv (RingHom.quotientKerEquivOfSurjective hqF).symm
  obtain ⟨ws, hwgen, hwlen, n, hn, hwn, _⟩ :=
    IsRegularLocalRing.exists_ofList_eq_maximalIdeal_length_eq_spanFinrank_and_ofList_take_eq
      (RingHom.ker qF) hreg
  let us := ws.map (Function.surjInv (Ideal.Quotient.mk_surjective (I := I)))
  have hus : us.map (Ideal.Quotient.mk I) = ws := by
    simp only [us, List.map_map]
    exact List.map_id'' (Function.surjInv_eq Ideal.Quotient.mk_surjective) ws
  have hperm : (us.take n ++ (ts ++ us.drop n)).Perm (ts ++ us) := by
    rw [← List.append_assoc]
    simpa using
      (show (us.take n ++ ts).Perm (ts ++ us.take n) from List.perm_append_comm).append_right
        (us.drop n)
  refine ⟨us.take n, us.drop n, ?_, hperm.length_eq.trans ?_, ?_⟩
  · rw [← ofList_append_lift_eq_maximalIdeal ts us (by rw [hus]; exact hwgen)]
    exact congrArg Ideal.span (Set.ext fun x ↦ hperm.mem_iff)
  · simpa [us, hwlen, add_comm] using hdim
  · have hm : (Ideal.ofList (us.take n)).map (Ideal.Quotient.mk I) = RingHom.ker qF := by
      rw [Ideal.map_ofList, List.map_take, hus, hwn]
    have h := congrArg (Ideal.comap (Ideal.Quotient.mk I)) hm
    rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker] at h

/-- Let `g : R → S` be a local homomorphism of regular local rings, and `xs` a minimal system of
generators of the maximal ideal of `R`.  If `vs ++ (g(xs) ++ ys)` is one for `S`, then `S ⧸ (vs)` is
regular and flat over `R`. -/
private theorem isRegularLocalRing_and_flat_quotient {R S : Type*} [CommRing R]
    [IsRegularLocalRing R] [CommRing S] [IsRegularLocalRing S] (g : R →+* S) [IsLocalHom g]
    (xs : List R) (vs ys : List S) (hxs : Ideal.ofList xs = maximalIdeal R)
    (hxlen : xs.length = (maximalIdeal R).spanFinrank)
    (hgen : Ideal.ofList (vs ++ (xs.map g ++ ys)) = maximalIdeal S)
    (hlen : (vs ++ (xs.map g ++ ys)).length = (maximalIdeal S).spanFinrank) :
    IsRegularLocalRing (S ⧸ Ideal.ofList vs) ∧
      ((Ideal.Quotient.mk (Ideal.ofList vs)).comp g).Flat := by
  let J := Ideal.ofList vs
  let π := Ideal.Quotient.mk J
  obtain ⟨hT, hdim⟩ := spanFinrank_quotient_add_length vs _ hgen hlen
  refine ⟨hT, ?_⟩
  have : IsLocalHom π := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  let : Algebra R (S ⧸ J) := (π.comp g).toAlgebra
  have : IsLocalHom (algebraMap R (S ⧸ J)) := RingHom.isLocalHom_comp π g
  have hrest : Ideal.ofList ((xs.map g ++ ys).map π) = maximalIdeal (S ⧸ J) := by
    rw [← map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective, ← hgen,
      Ideal.ofList_append, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_ofList]
  have hrestlen : ((xs.map g ++ ys).map π).length = (maximalIdeal (S ⧸ J)).spanFinrank := by
    rw [List.length_append] at hlen
    exact (List.length_map _).trans
      (Nat.add_left_cancel (hlen.trans (hdim.symm.trans (Nat.add_comm _ _))))
  have h :=
    ((IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
      (S ⧸ J)).1 _ hrest hrestlen).1.toIsWeaklyRegular
  rw [List.map_append, RingTheory.Sequence.isWeaklyRegular_append_iff, List.map_map] at h
  exact Module.Flat.of_ofList_eq_maximalIdeal_of_isWeaklyRegular_map (S ⧸ J) (S ⧸ J) xs hxs hxlen
    h.1

/-- Let `R → K` be surjective, and `q : T → B` a surjection of `R`-algebras onto a `K`-algebra.  If
the kernel of `q` is the extension of that of `R → K`, then `B = K ⊗ T`. -/
private theorem nonempty_tensorProduct_equiv_of_ker {R K T B : Type*} [CommRing R] [CommRing K]
    [CommRing T] [CommRing B] [Algebra R K] [Algebra R T] [Algebra R B] [Algebra K B]
    [IsScalarTower R K B] (hr : Function.Surjective (algebraMap R K)) (q : T →ₐ[R] B)
    (hq : Function.Surjective q)
    (hker : RingHom.ker q = (RingHom.ker (algebraMap R K)).map (algebraMap R T)) :
    Nonempty ((K ⊗[R] T) ≃ₐ[K] B) := by
  let φ : (K ⊗[R] T) →ₐ[K] B := AlgHom.liftEquiv R K T B q
  let i : T →ₐ[R] K ⊗[R] T := Algebra.TensorProduct.includeRight
  have hi : Function.Surjective i := Algebra.TensorProduct.includeRight_surjective T hr
  have hφ (t : T) : φ (i t) = q t := by simp [φ, i]
  have hqi : RingHom.ker q ≤ RingHom.ker i := by
    rw [hker, Ideal.map_le_iff_le_comap]
    intro r hr
    change i (algebraMap R T r) = 0
    rw [i.commutes, IsScalarTower.algebraMap_apply R K (K ⊗[R] T), hr, map_zero]
  refine ⟨AlgEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero φ).mpr fun z hz ↦ ?_, fun b ↦ ?_⟩⟩
  · obtain ⟨t, rfl⟩ := hi z
    exact hqi ((hφ t).symm.trans hz)
  · obtain ⟨t, rfl⟩ := hq b
    exact ⟨i t, hφ t⟩

/-- Let `A` be a Noetherian complete local ring and `f : A → B` a local homomorphism to a regular
complete local ring which kills the maximal ideal of `A`.  Then there are surjections `R → A` and `T
→ B` from local rings, with `T` Noetherian and complete, and a flat homomorphism `R → T` over `f`
such that `B` is the special fibre of `T`. -/
private theorem exists_flat_presentation {A : Type u} {B : Type v} [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] [CommRing B] [IsRegularLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] (f : A →+* B) [IsLocalHom f]
    (hf : maximalIdeal A ≤ RingHom.ker f) :
    ∃ (R T : Type (max u v)) (_ : CommRing R) (_ : CommRing T) (_ : IsLocalRing R)
      (_ : IsNoetherianRing T) (_ : IsLocalRing T) (_ : IsAdicComplete (maximalIdeal T) T)
      (p : R →+* A) (h : R →+* T) (q : T →+* B), Function.Surjective p ∧ h.Flat ∧
        Function.Surjective q ∧ f.comp p = q.comp h ∧ RingHom.ker q = (maximalIdeal R).map h := by
  obtain ⟨R, S, _, _, _, _, _, _, g, qA, qB, hqA, hqB, _, _, _, hcomm,
    ⟨xs, _, zs, hxs, hxlen, hys, hylen, rfl, _, _⟩, _⟩ :=
    exists_powerSeries_presentation_of_isLocalHom f
  have hkill : (maximalIdeal R).map g ≤ RingHom.ker qB := Ideal.map_le_iff_le_comap.mpr fun r hr ↦
    (RingHom.congr_fun hcomm r).symm.trans (hf (map_nonunit qA r hr))
  rw [← hxs, Ideal.map_ofList] at hkill
  obtain ⟨vs, ys, hgen, hlen, hker⟩ := exists_ofList_sup_eq_ker hqB _ zs hys hylen hkill
  obtain ⟨_, hflat⟩ := isRegularLocalRing_and_flat_quotient g xs vs ys hxs hxlen hgen hlen
  have hle : Ideal.ofList vs ≤ RingHom.ker qB := le_sup_left.trans hker.le
  refine ⟨R, S ⧸ Ideal.ofList vs, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, isAdicComplete_maximalIdeal_of_surjective (Ideal.Quotient.mk _)
      Ideal.Quotient.mk_surjective, qA, (Ideal.Quotient.mk _).comp g, Ideal.Quotient.lift _ qB hle,
    hqA, hflat, Ideal.Quotient.lift_surjective_of_surjective _ hle hqB, hcomm, ?_⟩
  rw [Ideal.ker_quotient_lift, ← hker, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq,
    ← Ideal.map_ofList, hxs, Ideal.map_map]

/-- Let `R → A` be a surjection of local rings, `T` an `R`-algebra, and `q` a surjection from `T`
onto an algebra `B` over the residue field of `A`.  If the kernel of `q` is the extension of the
maximal ideal of `R`, then `B` is the special fibre of `A ⊗ T`. -/
private theorem exists_specialFiber_equiv {A B R T : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] [Algebra (ResidueField A) B] [CommRing R] [IsLocalRing R] [CommRing T]
      [Algebra R A]
    [Algebra R T] (hp : Function.Surjective (algebraMap R A)) {q : T →+* B}
    (hq : Function.Surjective q) (hcomm : q.comp (algebraMap R T) =
      ((algebraMap (ResidueField A) B).comp (residue A)).comp (algebraMap R A))
    (hker : RingHom.ker q = (maximalIdeal R).map (algebraMap R T)) :
    ∃ c : A ⊗[R] T →+* B,
      c.comp (algebraMap A _) = (algebraMap (ResidueField A) B).comp (residue A) ∧
      Nonempty ((ResidueField A ⊗[A] (A ⊗[R] T)) ≃ₐ[ResidueField A] B) := by
  let : Algebra A B := ((algebraMap (ResidueField A) B).comp (residue A)).toAlgebra
  let : Algebra R (ResidueField A) := ((residue A).comp (algebraMap R A)).toAlgebra
  let : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R A (ResidueField A) := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R (ResidueField A) B := IsScalarTower.of_algebraMap_eq' rfl
  let qT : T →ₐ[R] B := { q with commutes' := RingHom.congr_fun hcomm }
  have hres : Function.Surjective (algebraMap R (ResidueField A)) := residue_surjective.comp hp
  obtain ⟨e⟩ := nonempty_tensorProduct_equiv_of_ker hres qT hq
    (by rw [ker_eq_maximalIdeal _ hres]; exact hker)
  exact ⟨(AlgHom.liftEquiv R A T B qT).toRingHom, (AlgHom.liftEquiv R A T B qT).comp_algebraMap,
    ⟨(Algebra.TensorProduct.cancelBaseChange R A (ResidueField A) (ResidueField A) T).trans e⟩⟩

/-- Let `A` be a Noetherian complete local ring, and `B` a Noetherian complete local algebra over
its residue field which is formally smooth for the topology of the maximal ideal.  Then `B` is the
special fibre of a Noetherian complete local `A`-algebra which is formally smooth for the topology
of the maximal ideal. -/
@[stacks 07NR,
  ega "0 19.7.2" "existence, J = 𝔪",
  ega "0 19.0.2" "III existence",
  ega "0 19.7.1.3" "A complete, B geom reg", ega "0 19.8.2" "(ii) existence", ega "0 22.2.7" "(i)"]
theorem exists_completeLocal_formallySmooth_lift {A : Type u} {B : Type v} [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] [CommRing B]
    [IsNoetherianRing B] [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B]
    [Algebra (ResidueField A) B]
    (hB : RingHom.FormallySmoothNAdic.{max u v} (algebraMap (ResidueField A) B) (maximalIdeal B)) :
    ∃ (C : Type (max u v)) (_ : CommRing C) (_ : IsNoetherianRing C)
      (_ : IsLocalRing C) (_ : IsAdicComplete (maximalIdeal C) C)
      (f : A →+* C) (_ : IsLocalHom f),
      RingHom.FormallySmoothNAdic.{max u v} f (maximalIdeal C) ∧
        letI : Algebra A C := f.toAlgebra
        Nonempty ((ResidueField A ⊗[A] C) ≃ₐ[ResidueField A] B) := by
  have : IsRegularLocalRing B := hB.isRegularLocalRing
  let f : A →+* B := (algebraMap (ResidueField A) B).comp (residue A)
  have : IsLocalHom f := RingHom.isLocalHom_comp _ _
  obtain ⟨R, T, _, _, _, _, _, _, p, h, q, hp, hflat, hq, hcomm, hker⟩ :=
    exists_flat_presentation f fun x hx ↦
      (congrArg (algebraMap (ResidueField A) B) ((residue_eq_zero_iff x).mpr hx)).trans (map_zero _)
  let : Algebra R A := p.toAlgebra
  let : Algebra R T := h.toAlgebra
  have : Module.Flat R T := hflat
  obtain ⟨c, hc, ⟨e⟩⟩ := exists_specialFiber_equiv hp hq hcomm.symm hker
  let C := A ⊗[R] T
  let i : T →+* C := Algebra.TensorProduct.includeRight.toRingHom
  have hi : Function.Surjective i := Algebra.TensorProduct.includeRight_surjective T hp
  have : Nontrivial C := c.domain_nontrivial
  have : IsLocalRing C := .of_surjective' i hi
  have : IsNoetherianRing C := isNoetherianRing_of_surjective T C i hi
  have : IsLocalHom (c.comp (algebraMap A C)) := hc ▸ ‹IsLocalHom f›
  have : IsLocalHom (algebraMap A C) := isLocalHom_of_comp _ c
  refine ⟨C, inferInstance, inferInstance, inferInstance,
    isAdicComplete_maximalIdeal_of_surjective i hi, algebraMap A C, inferInstance,
    formallySmoothNAdic_of_flat_of_specialFiber (.of_algEquiv e.symm hB), ?_⟩
  rw [toAlgebra_algebraMap]
  exact ⟨e⟩
