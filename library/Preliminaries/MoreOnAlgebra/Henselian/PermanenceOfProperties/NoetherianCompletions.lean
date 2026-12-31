/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Henselian/PermanenceOfProperties/NoetherianCompletions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Henselian.Criteria
public import Preliminaries.CommutativeAlgebra.Henselian.HenselizationUniversalProperty
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.BaseChange
public import Preliminaries.MoreOnAlgebra.EtaleCohomology.HenselianRings.StrictlyHenselianFiniteAlgebras
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NormalityAndDimension
public import Preliminaries.MoreOnAlgebra.TopologicalRings.Completion
import Preliminaries.CommutativeAlgebra.Rig.AdicBasic
import Preliminaries.MoreOnAlgebra.Properties.PrincipalOpens.GeometricBranches
import all Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NormalityAndDimension

/-!
# Permanence under henselization: Noetherian henselizations and completions

## References

* [Stacks Project, Tag 06LJ](https://stacks.math.columbia.edu/tag/06LJ)
-/

@[expose] public section

section

section

section

open IsLocalRing
open scoped TensorProduct

private theorem strictHenselization_noetherian_and_completion_flat.{u, v}
    {R Rh Rsh : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [CommRing Rsh] [IsLocalRing Rsh] [Algebra R Rsh] [Algebra Rh Rsh]
    [IsScalarTower R Rh Rsh] [IsLocalHom (algebraMap Rh Rsh)]
    (K : Type v) [Field K] [Algebra (ResidueField R) K]
    [IsSepClosure (ResidueField R) K]
    [IsHenselization R (ResidueField R) Rh] [IsHenselization R K Rsh] :
    IsNoetherianRing Rsh ∧
      RingHom.Flat (algebraMap Rsh (AdicCompletion (maximalIdeal Rsh) Rsh)) := by
  have := IsHenselization.henselian R (ResidueField R) (Rh := Rh)
  have := IsHenselization.henselian R K (Rh := Rsh)
  have := IsHenselization.isLocalHom (R := R) (L := ResidueField R) (Rh := Rh)
  have := IsSepClosure.sep_closed (ResidueField R) (K := K)
  obtain ⟨e, he⟩ := IsHenselization.exists_residueFieldEquiv (R := R) (L := K) (Rh := Rsh)
  have := isSepClosed_of_ringEquiv e
  obtain ⟨_, _, _, hm, _, _, ι, x, hb⟩ :=
    henselization_faithfullyFlat_and_quotient_basis
      (R := R) (Rh := Rh) (Rsh := Rsh) (κsep := K)
      (IsHenselization.ind_etale_of_universe_le (R := R) (ResidueField R))
      residueField_map_bijective_of_isHenselization
      (IsHenselization.ind_etale_of_universe_le (R := R) K) ⟨e, he⟩
  have : Module.Flat R (AdicCompletion (maximalIdeal Rsh) Rsh) :=
    completion_flat_of_quotient_basis (maximalIdeal R) (maximalIdeal Rsh) hm x hb
  have hflat : Module.Flat Rsh (AdicCompletion (maximalIdeal Rsh) Rsh) :=
    flat_of_ind_etale_of_flat (AdicCompletion (maximalIdeal Rsh) Rsh)
      (IsHenselization.ind_etale_of_universe_le (R := R) K (Rh := Rsh))
  have hfg : (maximalIdeal Rsh).FG :=
    hm ▸ (maximalIdeal R).fg_of_isNoetherianRing.map _
  have := AdicCompletion.isLocalRing_of_fg hfg
  have := AdicCompletion.algebraMap_isLocalHom_of_fg hfg
  have := adicCompletion_isNoetherianRing_of_fg hfg
  have hfaith : Module.FaithfullyFlat Rsh (AdicCompletion (maximalIdeal Rsh) Rsh) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact ⟨RingHom.FaithfullyFlat.isNoetherianRing
    (algebraMap Rsh (AdicCompletion (maximalIdeal Rsh) Rsh))
    (RingHom.faithfullyFlat_algebraMap_iff.mpr hfaith) inferInstance,
    RingHom.flat_algebraMap_iff.mpr hflat⟩

private theorem noetherian_henselizations.{u, v}
    (R Rh Rsh : Type u) [CommRing R] [IsLocalRing R]
    [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [CommRing Rsh] [IsLocalRing Rsh] [Algebra R Rsh]
    (K : Type v) [Field K] [Algebra (ResidueField R) K]
    [IsSepClosure (ResidueField R) K]
    [IsHenselization R (ResidueField R) Rh] [IsHenselization R K Rsh] :
    (IsNoetherianRing R ↔ IsNoetherianRing Rh) ∧
      (IsNoetherianRing R ↔ IsNoetherianRing Rsh) := by
  have := IsHenselization.henselian R K (Rh := Rsh)
  have := IsHenselization.isLocalHom (R := R) (L := ResidueField R) (Rh := Rh)
  have := IsHenselization.isLocalHom (R := R) (L := K) (Rh := Rsh)
  let f : Rh →ₐ[R] Rsh := HenselianLocalRing.indEtaleAlgHom
    (Sh := Rsh)
    (IsHenselization.ind_etale (R := R) (L := ResidueField R) (Rh := Rh))
    residueField_map_bijective_of_isHenselization.surjective
  have hf : IsLocalHom f := HenselianLocalRing.isLocalHom_indEtaleAlgHom
    (Sh := Rsh)
    (IsHenselization.ind_etale (R := R) (L := ResidueField R) (Rh := Rh))
    residueField_map_bijective_of_isHenselization.surjective
  let : Algebra Rh Rsh := f.toRingHom.toAlgebra
  have : IsScalarTower R Rh Rsh := IsScalarTower.of_algebraMap_eq (fun r ↦ (f.commutes r).symm)
  have : IsLocalHom (algebraMap Rh Rsh) := ⟨hf.map_nonunit⟩
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · exact (henselization_completion_initial_properties (R := R) (Rh := Rh) (Rsh := Rsh) K).1
  · exact isNoetherianRing_of_henselization (R := R) (S := Rh) (ResidueField R)
  · exact (strictHenselization_noetherian_and_completion_flat (R := R) (Rh := Rh) (Rsh := Rsh) K).1
  · exact isNoetherianRing_of_henselization (R := R) (S := Rsh) K

open scoped Topology
open Filter

open DCAG.FormallySmooth.TopologicalRings

private alias continuous_adic_of_map_le := Rig.continuous_adic_of_map_le

private theorem adicCompletion_approx
    {R : Type*} [CommRing R] (I : Ideal R) (hI : I.FG)
    (x : AdicCompletion I R) (n : ℕ) :
    ∃ r : R, x - algebraMap R (AdicCompletion I R) r ∈
      (I.map (algebraMap R (AdicCompletion I R))) ^ n := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  refine ⟨r, ?_⟩
  rw [← AdicCompletion.ker_evalₐ I hI, RingHom.mem_ker, map_sub]
  simpa [AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of] using sub_eq_zero.mpr hr.symm

private theorem completion_ext_to_discrete
    {R A : Type*} [CommRing R] [CommRing A] [TopologicalSpace A] [DiscreteTopology A]
    (I : Ideal R) (hI : I.FG) (f g : AdicCompletion I R →+* A)
    (hf : @Continuous _ A (I.map (algebraMap R (AdicCompletion I R))).adicTopology _ f)
    (hg : @Continuous _ A (I.map (algebraMap R (AdicCompletion I R))).adicTopology _ g)
    (h : f.comp (algebraMap R (AdicCompletion I R)) =
      g.comp (algebraMap R (AdicCompletion I R))) : f = g := by
  obtain ⟨n, hn⟩ := (continuous_ringHom_to_discrete_iff _ f).mp hf
  obtain ⟨m, hm⟩ := (continuous_ringHom_to_discrete_iff _ g).mp hg
  ext x
  obtain ⟨r, hr⟩ := adicCompletion_approx I hI x (max n m)
  have key (φ : AdicCompletion I R →+* A) (k : ℕ)
      (hk : (I.map (algebraMap R (AdicCompletion I R))) ^ k ≤ RingHom.ker φ)
      (hle : k ≤ max n m) : φ x = φ (algebraMap R (AdicCompletion I R) r) := by
    exact (RingHom.sub_mem_ker_iff φ).mp (hk (Ideal.pow_le_pow_right hle hr))
  rw [key f n hn (le_max_left n m), key g m hm (le_max_right n m)]
  exact RingHom.congr_fun h r

private theorem completion_extend_to_discrete
    {R A : Type*} [CommRing R] [CommRing A] [TopologicalSpace A] [DiscreteTopology A]
    (I : Ideal R) (hI : I.FG) (f : R →+* A)
    (hf : @Continuous R A I.adicTopology _ f) :
    ∃ g : AdicCompletion I R →+* A,
      @Continuous _ A (I.map (algebraMap R (AdicCompletion I R))).adicTopology _ g ∧
      g.comp (algebraMap R (AdicCompletion I R)) = f := by
  obtain ⟨n, hn⟩ := (continuous_ringHom_to_discrete_iff I f).mp hf
  let g := (Ideal.Quotient.lift (I ^ n) f hn).comp (AdicCompletion.evalₐ I n).toRingHom
  refine ⟨g, (continuous_ringHom_to_discrete_iff _ g).mpr ⟨n, ?_⟩, ?_⟩
  · rw [← AdicCompletion.ker_evalₐ I hI]
    intro x hx
    change (Ideal.Quotient.lift (I ^ n) f hn) (AdicCompletion.evalₐ I n x) = 0
    rw [show AdicCompletion.evalₐ I n x = 0 from hx, map_zero]
  · ext r
    exact Ideal.Quotient.lift_mk (I ^ n) f hn

private theorem completionMap_comp_algebraMap
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (I : Ideal R) (J : Ideal S) (hIJ : I.map f ≤ J) :
    (adicCompletionMap f I J hIJ).comp
      (algebraMap R (AdicCompletion I R)) =
      (algebraMap S (AdicCompletion J S)).comp f := by
  ext r : 1
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [RingHom.comp_apply, RingHom.comp_apply, adicCompletionMap_evalₐ]
  simp [AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of]

/-- The map of completions is continuous for the adic topologies. -/
private theorem continuous_adicCompletionMap
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (I : Ideal R) (J : Ideal S) (hIJ : I.map f ≤ J) :
    @Continuous _ _ (I.map (algebraMap R (AdicCompletion I R))).adicTopology
      (J.map (algebraMap S (AdicCompletion J S))).adicTopology (adicCompletionMap f I J hIJ) := by
  refine continuous_adic_of_map_le _ _ _ ?_
  rw [Ideal.map_map, completionMap_comp_algebraMap, ← Ideal.map_map]
  exact Ideal.map_mono hIJ

private theorem formallySmooth_completionMap.{u, v, w}
    {R : Type v} {S : Type w} [CommRing R] [CommRing S]
    (I : Ideal R) (J : Ideal S) (hI : I.FG) (hJ : J.FG)
    (f : R →+* S) (hIJ : I.map f ≤ J)
    (hsm : letI : TopologicalSpace R := ⊥
      letI : DiscreteTopology R := ⟨rfl⟩
      letI : TopologicalSpace S := J.adicTopology
      letI : IsTopologicalRing S := J.nonarchimedean.toIsTopologicalRing
      RingHom.FormallySmoothTop.{u} f) :
    let Ihat := I.map (algebraMap R (AdicCompletion I R))
    let Jhat := J.map (algebraMap S (AdicCompletion J S))
    letI : TopologicalSpace (AdicCompletion I R) := Ihat.adicTopology
    letI : IsTopologicalRing (AdicCompletion I R) := Ihat.nonarchimedean.toIsTopologicalRing
    letI : IsLinearTopology (AdicCompletion I R) (AdicCompletion I R) := Ihat.isLinearTopology
    letI : TopologicalSpace (AdicCompletion J S) := Jhat.adicTopology
    letI : IsTopologicalRing (AdicCompletion J S) := Jhat.nonarchimedean.toIsTopologicalRing
    letI : IsLinearTopology (AdicCompletion J S) (AdicCompletion J S) := Jhat.isLinearTopology
    IsFormallySmooth.{u} (adicCompletionMap f I J hIJ) := by
  let Ihat := I.map (algebraMap R (AdicCompletion I R))
  let Jhat := J.map (algebraMap S (AdicCompletion J S))
  let : TopologicalSpace (AdicCompletion I R) := Ihat.adicTopology
  let : IsTopologicalRing (AdicCompletion I R) := Ihat.nonarchimedean.toIsTopologicalRing
  let : IsLinearTopology (AdicCompletion I R) (AdicCompletion I R) := Ihat.isLinearTopology
  let : TopologicalSpace (AdicCompletion J S) := Jhat.adicTopology
  let : IsTopologicalRing (AdicCompletion J S) := Jhat.nonarchimedean.toIsTopologicalRing
  let : IsLinearTopology (AdicCompletion J S) (AdicCompletion J S) := Jhat.isLinearTopology
  have hF := completionMap_comp_algebraMap f I J hIJ
  have hFcont := continuous_adicCompletionMap f I J hIJ
  refine ⟨hFcont, fun A _ _ _ K hK a ha b hb hab ↦ ?_⟩
  let : TopologicalSpace S := J.adicTopology
  let : IsTopologicalRing S := J.nonarchimedean.toIsTopologicalRing
  let : TopologicalSpace R := ⊥
  let : DiscreteTopology R := ⟨rfl⟩
  have hcomm : (b.comp (algebraMap S (AdicCompletion J S))).comp f =
      (Ideal.Quotient.mk K).comp (a.comp (algebraMap R (AdicCompletion I R))) := by
    rw [RingHom.comp_assoc, ← hF, ← RingHom.comp_assoc, hab, RingHom.comp_assoc]
  obtain ⟨g, hg, hgf, hπg⟩ := hsm A K hK (a.comp (algebraMap R (AdicCompletion I R)))
    continuous_of_discreteTopology (b.comp (algebraMap S (AdicCompletion J S)))
    (hb.comp (continuous_adic_of_map_le J Jhat _ le_rfl)) hcomm
  obtain ⟨G, hG, hGg⟩ := completion_extend_to_discrete J hJ g hg
  refine ⟨G, hG, ?_, ?_⟩
  · apply completion_ext_to_discrete I hI (G.comp _) a (hG.comp hFcont) ha
    rw [RingHom.comp_assoc, hF, ← RingHom.comp_assoc, hGg, hgf]
  · have : DiscreteTopology (A ⧸ K) :=
      QuotientAddGroup.discreteTopology (isOpen_discrete (K : Set A))
    apply completion_ext_to_discrete J hJ ((Ideal.Quotient.mk K).comp G) b
      ((show Continuous (Ideal.Quotient.mk K) from continuous_of_discreteTopology).comp hG) hb
    rw [RingHom.comp_assoc, hGg, hπg]

open CategoryTheory CategoryTheory.Limits in
private theorem ind_etale_of_base_equiv.{u}
    {R S A : Type u} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R A] [Algebra S A] (e : S ≃+* R)
    (he : ∀ s, algebraMap S A s = algebraMap R A (e s))
    (h : (CommAlgCat.etale R).ind.{u} (CommAlgCat.of R A)) :
    (CommAlgCat.etale S).ind.{u} (CommAlgCat.of S A) := by
  let E := (commAlgCatEquivUnder (.of R)).trans
    ((Under.mapIso e.toCommRingCatIso).trans (commAlgCatEquivUnder (.of S)).symm)
  obtain ⟨J, _, _, pres, hp⟩ := h
  refine ⟨J, inferInstance, inferInstance, (pres.map E.functor).ofIso ?_, fun j ↦ ?_⟩
  · let B : CommAlgCat S := E.functor.obj (CommAlgCat.of R A)
    let f : B ≃ₐ[S] A := { toRingEquiv := RingEquiv.refl A, commutes' := fun s ↦ (he s).symm }
    exact CommAlgCat.isoMk f
  · let B := pres.diag.obj j
    let : Algebra S R := e.toRingHom.toAlgebra
    let : Algebra S B := ((algebraMap R B).comp e.toRingHom).toAlgebra
    have : IsScalarTower S R B := IsScalarTower.of_algebraMap_eq' rfl
    have : Algebra.Etale S R := RingHom.Etale.toAlgebra (RingHom.Etale.of_bijective e.bijective)
    have : Algebra.Etale R B := hp j
    exact Algebra.Etale.comp S R B

private theorem henselization_of_base_equiv.{u, v, w}
    {R S A : Type u} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
    [CommRing A] [IsLocalRing A] [Algebra R A] [Algebra S A]
    {K : Type v} [Field K] [Algebra (ResidueField R) K]
    {L : Type w} [Field L] [Algebra (ResidueField S) L]
    [IsHenselization R K A]
    (e : S ≃+* R) (he : ∀ s, algebraMap S A s = algebraMap R A (e s))
    (eL : L ≃+* K)
    (hL : ∀ s, eL (algebraMap (ResidueField S) L (residue S s)) =
      algebraMap (ResidueField R) K (residue R (e s))) : IsHenselization S L A := by
  obtain ⟨a, ha⟩ := IsHenselization.exists_residueFieldEquiv (R := R) (L := K) (Rh := A)
  apply IsHenselization.of_ind_etale.{u,w} (IsHenselization.henselian R K)
    (ind_etale_of_base_equiv e he (IsHenselization.ind_etale_of_universe_le.{u,v} K))
  exact ⟨eL.trans a, fun s ↦ by rw [RingEquiv.trans_apply, hL, ha, ← he]⟩

private theorem henselization_of_algEquiv.{u, v}
    {R A B : Type u} [CommRing R] [IsLocalRing R]
    [CommRing A] [IsLocalRing A] [Algebra R A]
    [CommRing B] [IsLocalRing B] [Algebra R B]
    (K : Type v) [Field K] [Algebra (ResidueField R) K]
    [IsHenselization R K A] (e : A ≃ₐ[R] B) : IsHenselization R K B := by
  have := IsHenselization.henselian R K (Rh := A)
  obtain ⟨a, ha⟩ := IsHenselization.exists_residueFieldEquiv (R := R) (L := K) (Rh := A)
  apply IsHenselization.of_ind_etale.{u,v}
    (DCAG.Henselian.henselianLocalRing_of_ringEquiv e.toRingEquiv)
    ((CommAlgCat.etale R).ind.prop_of_iso (CommAlgCat.isoMk e)
      (IsHenselization.ind_etale_of_universe_le.{u,v} K))
  refine ⟨a.trans (ResidueField.mapEquiv e.toRingEquiv), fun r ↦ ?_⟩
  change ResidueField.map (e : A →+* B) (a _) = _
  rw [ha, ResidueField.map_residue]
  exact congrArg (residue B) (e.commutes r)

private theorem isHenselization_self.{u} (R : Type u) [CommRing R] [HenselianLocalRing R] :
    IsHenselization R (ResidueField R) R := by
  apply IsHenselization.of_ind_etale.{u,u} inferInstance
    ((CommAlgCat.etale R).le_ind _ (show Algebra.Etale R R from inferInstance))
  exact ⟨RingEquiv.refl _, fun _ ↦ rfl⟩

private theorem strictHenselization_tensorProduct.{u}
    (R S Rh Rsh K : Type u)
    [CommRing R] [IsLocalRing R] [CommRing S] [HenselianLocalRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)]
    [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsHenselization R (ResidueField R) Rh]
    [Algebra Rh S] [IsScalarTower R Rh S]
    [CommRing Rsh] [IsLocalRing Rsh] [Algebra R Rsh] [Algebra Rh Rsh]
    [IsScalarTower R Rh Rsh] [Field K]
    [Algebra (ResidueField R) K] [IsSepClosure (ResidueField R) K]
    [Algebra (ResidueField S) K] [IsSepClosure (ResidueField S) K]
    [IsHenselization R K Rsh]
    (hres : Function.Bijective (ResidueField.map (algebraMap R S)))
    (hK : ∀ x, algebraMap (ResidueField S) K (ResidueField.map (algebraMap R S) x) =
      algebraMap (ResidueField R) K x) :
    ∃ hT : IsLocalRing (TensorProduct Rh S Rsh),
      letI := hT
      IsHenselization S K (TensorProduct Rh S Rsh) := by
  have := isHenselization_self S
  obtain ⟨B, _, _, aSB, _, _, _, hhB, _, hiB, _, eB, heB⟩ :=
    IsLocalRing.exists_strictHenselization S S
      (IsHenselization.ind_etale_of_universe_le.{u,u} (ResidueField S))
      (by simpa using
        (Function.surjective_id : Function.Surjective (id : ResidueField S → ResidueField S))) K
  let := aSB
  have : IsHenselization S K B := IsHenselization.of_ind_etale.{u,u} hhB hiB ⟨eB, heB⟩
  let : Algebra R B := ((algebraMap S B).comp (algebraMap R S)).toAlgebra
  let : Algebra Rh B := ((algebraMap S B).comp (algebraMap Rh S)).toAlgebra
  have : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower Rh S B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R Rh B := IsScalarTower.of_algebraMap_eq fun r ↦
    congrArg (algebraMap S B) (IsScalarTower.algebraMap_apply R Rh S r)
  obtain ⟨eRsh, heRsh⟩ := IsHenselization.exists_residueFieldEquiv (R := R) (L := K) (Rh := Rsh)
  obtain ⟨-, -, -, e, -⟩ := IsHenselization.exists_algEquiv_tensorProduct_strictHenselization
    (Rp := R) (Sq := S) (Rh := Rh) (Sh := S) (Rsh := Rsh) (Ssh := B) hres hK eRsh heRsh eB heB
  have : IsLocalRing (TensorProduct Rh S Rsh) := e.toRingEquiv.isLocalRing
  exact ⟨inferInstance, henselization_of_algEquiv K e⟩

/-- If every element of `C` is congruent modulo `𝔞 C` to an element of `A`, then every element of
`C ⊗[A] B` is congruent modulo the extension of `𝔞` to an element of `B`. -/
private theorem exists_sub_one_tmul_mem {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] {𝔞 : Ideal A}
    (h : ∀ c : C, ∃ x : A, c - algebraMap A C x ∈ 𝔞.map (algebraMap A C)) (t : C ⊗[A] B) :
    ∃ b : B, t - 1 ⊗ₜ[A] b ∈ 𝔞.map (algebraMap A (C ⊗[A] B)) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨b, hb⟩ := hx
    obtain ⟨b', hb'⟩ := hy
    refine ⟨b + b', ?_⟩
    rw [TensorProduct.tmul_add, add_sub_add_comm]
    exact add_mem hb hb'
  | tmul c b =>
    obtain ⟨x, hx⟩ := h c
    refine ⟨algebraMap A B x * b, ?_⟩
    have hc : c ⊗ₜ[A] b - (1 : C) ⊗ₜ[A] (algebraMap A B x * b) =
        algebraMap C (C ⊗[A] B) (c - algebraMap A C x) * (1 : C) ⊗ₜ[A] b := by
      rw [← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul, ← TensorProduct.sub_tmul]
      simp [Algebra.smul_def]
    rw [hc, IsScalarTower.algebraMap_eq A C (C ⊗[A] B), ← Ideal.map_map]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hx)

/-- If `C → A ⧸ 𝔞` is a map of `A`-algebras, then `B ⧸ 𝔞 B` embeds into the quotient of `C ⊗[A] B`
by the extension of `𝔞`. -/
private theorem mem_map_of_one_tmul_mem {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] {𝔞 : Ideal A} (γ : C →ₐ[A] A ⧸ 𝔞) {b : B}
    (hb : (1 : C) ⊗ₜ[A] b ∈ 𝔞.map (algebraMap A (C ⊗[A] B))) : b ∈ 𝔞.map (algebraMap A B) := by
  let F : C ⊗[A] B →ₐ[A] B ⧸ 𝔞.map (algebraMap A B) := Algebra.TensorProduct.lift
    ((Ideal.quotientMapₐ _ (Algebra.ofId A B) Ideal.le_comap_map).comp γ)
    (Ideal.Quotient.mkₐ A _) fun _ _ ↦ Commute.all _ _
  have hF : 𝔞.map (algebraMap A (C ⊗[A] B)) ≤ RingHom.ker F := Ideal.map_le_iff_le_comap.mpr
    fun x hx ↦ (F.commutes x).trans (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx))
  have h : F (1 ⊗ₜ[A] b) = Ideal.Quotient.mk _ b := by
    refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
    exact (congrArg (· * _) (map_one _)).trans (one_mul _)
  exact Ideal.Quotient.eq_zero_iff_mem.mp (h.symm.trans (hF hb))

/-- Base change along a ring isomorphic to the `I`-adic completion of `A` does not change the
quotients by the powers of `J = I B`. -/
private theorem quotient_tensor_completion_equiv
    {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C]
    (I : Ideal A) (hI : I.FG) (J : Ideal B) (hJ : I.map (algebraMap A B) = J)
    (e : C ≃ₐ[A] AdicCompletion I A) (n : ℕ) :
    ∃ q : (B ⧸ J ^ n) ≃+*
      ((C ⊗[A] B) ⧸ (J.map (Algebra.TensorProduct.includeRight : B →ₐ[A] C ⊗[A] B)) ^ n),
      ∀ b : B, q (Ideal.Quotient.mk _ b) =
        Ideal.Quotient.mk _ (Algebra.TensorProduct.includeRight b) := by
  let r : B →ₐ[A] C ⊗[A] B := Algebra.TensorProduct.includeRight
  have hJn : J ^ n = (I ^ n).map (algebraMap A B) := by rw [← hJ, Ideal.map_pow]
  have hT : J.map r ^ n = (I ^ n).map (algebraMap A (C ⊗[A] B)) := by
    rw [← Ideal.map_pow, hJn, ← r.comp_algebraMap]
    exact Ideal.map_map _ _
  have h (c : C) : ∃ x : A, c - algebraMap A C x ∈ (I ^ n).map (algebraMap A C) := by
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n (e c))
    refine ⟨x, ?_⟩
    have hc : e (c - algebraMap A C x) ∈ (I ^ n).map (algebraMap A (AdicCompletion I A)) := by
      rw [Ideal.map_pow, ← AdicCompletion.ker_evalₐ I hI, RingHom.mem_ker]
      change AdicCompletion.evalₐ I n (e _) = 0
      simp [map_sub, e.commutes, ← hx, AlgHom.commutes]
    have := Ideal.mem_map_of_mem e.symm.toAlgHom.toRingHom hc
    rw [Ideal.map_map, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap] at this
    exact Eq.mp (congrArg (· ∈ (I ^ n).map (algebraMap A C))
      (e.symm_apply_apply (c - algebraMap A C x))) this
  let β := Ideal.quotientMap (J.map r ^ n) r.toRingHom
    (Ideal.map_le_iff_le_comap.mp (Ideal.map_pow r.toRingHom J n).le)
  refine ⟨RingEquiv.ofBijective β ⟨(injective_iff_map_eq_zero β).mpr fun b hb ↦ ?_, fun t ↦ ?_⟩,
    fun b ↦ rfl⟩
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Ideal.Quotient.eq_zero_iff_mem, hJn]
    exact mem_map_of_one_tmul_mem ((AdicCompletion.evalₐ I n).comp e.toAlgHom)
      (hT ▸ Ideal.Quotient.eq_zero_iff_mem.mp hb)
  · obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨b, hb⟩ := exists_sub_one_tmul_mem h t
    exact ⟨Ideal.Quotient.mk _ b, (Ideal.Quotient.eq.mpr (hT ▸ hb)).symm⟩

private theorem henselization_of_residue_equiv.{u, v, w}
    {R A : Type u} [CommRing R] [IsLocalRing R]
    [CommRing A] [IsLocalRing A] [Algebra R A]
    {K : Type v} {L : Type w} [Field K] [Field L]
    [Algebra (ResidueField R) K] [Algebra (ResidueField R) L]
    [IsHenselization R K A] (e : L ≃+* K)
    (he : ∀ x, e (algebraMap (ResidueField R) L x) = algebraMap (ResidueField R) K x) :
    IsHenselization R L A := by
  obtain ⟨a, ha⟩ := IsHenselization.exists_residueFieldEquiv (R := R) (L := K) (Rh := A)
  exact ⟨IsHenselization.henselian R K,
    IsHenselization.ind_etale (R := R) (L := K), e.trans a,
    fun r ↦ by rw [RingEquiv.trans_apply, he, ha]⟩

private theorem strictHenselization_tensorProduct_of_residue_equiv.{u, v}
    (R S Rh Rsh : Type u) (K : Type v)
    [CommRing R] [IsLocalRing R] [CommRing S] [HenselianLocalRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)]
    [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsHenselization R (ResidueField R) Rh]
    [Algebra Rh S] [IsScalarTower R Rh S] [IsLocalHom (algebraMap Rh S)]
    [CommRing Rsh] [IsLocalRing Rsh] [Algebra R Rsh] [Algebra Rh Rsh]
    [IsScalarTower R Rh Rsh] [Field K]
    [Algebra (ResidueField R) K] [IsSepClosure (ResidueField R) K]
    [Algebra (ResidueField S) K] [IsSepClosure (ResidueField S) K]
    [IsHenselization R K Rsh]
    (hres : Function.Bijective (ResidueField.map (algebraMap R S)))
    (hK : ∀ x, algebraMap (ResidueField S) K (ResidueField.map (algebraMap R S) x) =
      algebraMap (ResidueField R) K x) :
    ∃ hT : IsLocalRing (TensorProduct Rh S Rsh),
      letI := hT
      IsHenselization S K (TensorProduct Rh S Rsh) := by
  obtain ⟨a, ha⟩ := IsHenselization.exists_residueFieldEquiv (R := R) (L := K) (Rh := Rsh)
  let L := ResidueField Rsh
  let : Algebra (ResidueField R) L := (a.toRingHom.comp (algebraMap (ResidueField R) K)).toAlgebra
  let : Algebra (ResidueField S) L := (a.toRingHom.comp (algebraMap (ResidueField S) K)).toAlgebra
  have : IsSepClosure (ResidueField R) L :=
    AlgebraicGeometry.isSepClosure_of_equiv_equiv (RingEquiv.refl _) a (by ext x; rfl)
  have : IsSepClosure (ResidueField S) L :=
    AlgebraicGeometry.isSepClosure_of_equiv_equiv (RingEquiv.refl _) a (by ext x; rfl)
  have : IsHenselization R L Rsh := henselization_of_residue_equiv a.symm
    (fun x ↦ a.symm_apply_apply _)
  have hL (x : ResidueField R) : algebraMap (ResidueField S) L
      (ResidueField.map (algebraMap R S) x) = algebraMap (ResidueField R) L x :=
    congrArg a (hK x)
  obtain ⟨hT, hhT⟩ := strictHenselization_tensorProduct R S Rh Rsh L hres hL
  let := hT
  let := hhT
  exact ⟨hT, henselization_of_residue_equiv a (fun _ ↦ rfl)⟩

/-- For a Henselian local ring `S` over the henselization of `R` with the residue field of `R`, a
separable closure of the residue field of `R` is one of that of `S`, and base change to `S` turns
the strict henselization of `R` into that of `S`. -/
private theorem exists_algebra_isHenselization_tensorProduct.{u, v}
    (R S Rh Rsh : Type u) (K : Type v)
    [CommRing R] [IsLocalRing R] [CommRing S] [HenselianLocalRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)]
    [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsHenselization R (ResidueField R) Rh]
    [Algebra Rh S] [IsScalarTower R Rh S] [IsLocalHom (algebraMap Rh S)]
    [CommRing Rsh] [IsLocalRing Rsh] [Algebra R Rsh] [Algebra Rh Rsh]
    [IsScalarTower R Rh Rsh] [Field K]
    [Algebra (ResidueField R) K] [IsSepClosure (ResidueField R) K]
    [IsHenselization R K Rsh]
    (hres : Function.Bijective (ResidueField.map (algebraMap R S))) :
    ∃ aK : Algebra (ResidueField S) K,
      letI := aK
      (∀ x, algebraMap (ResidueField S) K (ResidueField.map (algebraMap R S) x) =
        algebraMap (ResidueField R) K x) ∧
      IsSepClosure (ResidueField S) K ∧
      ∃ hT : IsLocalRing (S ⊗[Rh] Rsh),
        letI := hT
        IsHenselization S K (S ⊗[Rh] Rsh) := by
  let e := RingEquiv.ofBijective _ hres
  let : Algebra (ResidueField S) K :=
    ((algebraMap (ResidueField R) K).comp e.symm.toRingHom).toAlgebra
  have hK (x : ResidueField R) : algebraMap (ResidueField S) K
      (ResidueField.map (algebraMap R S) x) = algebraMap (ResidueField R) K x :=
    congrArg (algebraMap (ResidueField R) K) (e.symm_apply_apply x)
  have hsep : IsSepClosure (ResidueField S) K :=
    AlgebraicGeometry.isSepClosure_of_equiv_equiv e (RingEquiv.refl K) (RingHom.ext hK)
  exact ⟨inferInstance, hK, hsep,
    strictHenselization_tensorProduct_of_residue_equiv R S Rh Rsh K hres hK⟩

private theorem completion_tensor_equiv
    {A B C : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] [CommRing C]
    [Algebra A B] [Algebra A C]
    [IsLocalRing (C ⊗[A] B)]
    (hA : (maximalIdeal A).FG)
    (hB : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    (hT : (maximalIdeal B).map
      (Algebra.TensorProduct.includeRight : B →ₐ[A] C ⊗[A] B) = maximalIdeal (C ⊗[A] B))
    (e : C ≃ₐ[A] AdicCompletion (maximalIdeal A) A) :
    ∃ E : AdicCompletion (maximalIdeal (C ⊗[A] B)) (C ⊗[A] B) ≃+*
      AdicCompletion (maximalIdeal B) B,
      ∀ b : B, E (algebraMap (C ⊗[A] B) _ (Algebra.TensorProduct.includeRight b)) =
        algebraMap B _ b := by
  let r : B →ₐ[A] C ⊗[A] B := Algebra.TensorProduct.includeRight
  have hq (n : ℕ) : ∃ q : (B ⧸ maximalIdeal B ^ n) ≃+*
      ((C ⊗[A] B) ⧸ maximalIdeal (C ⊗[A] B) ^ n),
      ∀ b : B, q (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (r.toRingHom b) := by
    obtain ⟨q, hq⟩ := quotient_tensor_completion_equiv
      (maximalIdeal A) hA (maximalIdeal B) hB e n
    let eq := Ideal.quotientEquivAlgOfEq A (congrArg (fun I ↦ I ^ n) hT)
    refine ⟨q.trans eq.toRingEquiv, fun b ↦ ?_⟩
    change eq (q (Ideal.Quotient.mk _ b)) = _
    rw [hq]
    exact Ideal.quotientEquivAlgOfEq_mk A _ _
  obtain ⟨E, hE⟩ := exists_adicCompletion_equiv_of_quotient_equiv r.toRingHom
    (maximalIdeal B) (maximalIdeal (C ⊗[A] B)) hT.le hq
  refine ⟨E.symm, fun b ↦ ?_⟩
  apply E.injective
  rw [RingEquiv.apply_symm_apply]
  exact (hE b).symm

/-- If `𝔪_A B = 𝔪_B` and `𝔪_A C = 𝔪_C`, and `𝔪_C` generates the maximal ideal of `C ⊗[A] B`, then so
does `𝔪_B`. -/
private theorem map_includeRight_maximalIdeal {A B C : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] [CommRing C] [IsLocalRing C] [Algebra A B] [Algebra A C]
    [IsLocalRing (C ⊗[A] B)] (hB : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    (hC : (maximalIdeal A).map (algebraMap A C) = maximalIdeal C)
    (hT : (maximalIdeal C).map (algebraMap C (C ⊗[A] B)) = maximalIdeal (C ⊗[A] B)) :
    (maximalIdeal B).map (Algebra.TensorProduct.includeRight : B →ₐ[A] C ⊗[A] B) =
      maximalIdeal (C ⊗[A] B) := by
  rw [← hT, ← hC, ← hB, Ideal.map_map, ← IsScalarTower.algebraMap_eq A C (C ⊗[A] B),
    ← (Algebra.TensorProduct.includeRight : B →ₐ[A] C ⊗[A] B).comp_algebraMap]
  exact Ideal.map_map _ _

/-- The maximal ideal of the henselization generates the maximal ideal of the completion. -/
private theorem map_maximalIdeal_completion_eq.{u} {R Rh : Type u} [CommRing R] [IsLocalRing R]
    [CommRing Rh] [IsLocalRing Rh]
    (e : AdicCompletion (maximalIdeal R) R ≃+* AdicCompletion (maximalIdeal Rh) Rh)
    [IsNoetherianRing Rh] [IsLocalRing (AdicCompletion (maximalIdeal Rh) Rh)]
    [IsLocalRing (AdicCompletion (maximalIdeal R) R)] :
    letI : Algebra Rh (AdicCompletion (maximalIdeal R) R) :=
      (e.symm.toRingHom.comp (algebraMap Rh (AdicCompletion (maximalIdeal Rh) Rh))).toAlgebra
    (maximalIdeal Rh).map (algebraMap Rh (AdicCompletion (maximalIdeal R) R)) =
      maximalIdeal (AdicCompletion (maximalIdeal R) R) := by
  let C : Type u := AdicCompletion (maximalIdeal R) R
  let D : Type u := AdicCompletion (maximalIdeal Rh) Rh
  change (maximalIdeal Rh).map (e.symm.toRingHom.comp (algebraMap Rh D)) = _
  rw [← Ideal.map_map, ← AdicCompletion.maximalIdeal_eq_map_of_fg
    (maximalIdeal Rh).fg_of_isNoetherianRing]
  exact map_ringEquiv_maximalIdeal e.symm

/-- For a Noetherian local ring `R`, the completion `R^` is Henselian with the henselization of `R`
over it, `R^ ⊗ R^sh` is its strict henselization, and the completion of `R^ ⊗ R^sh` is that of
`R^sh`. -/
private theorem isHenselization_completion_tensorProduct.{u, v}
    (R Rh Rsh : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh] [IsNoetherianRing Rh]
    [CommRing Rsh] [IsLocalRing Rsh] [Algebra R Rsh]
    (κsep : Type v) [Field κsep] [Algebra (ResidueField R) κsep]
    [IsSepClosure (ResidueField R) κsep]
    [IsHenselization R (ResidueField R) Rh] [IsHenselization R κsep Rsh]
    [Algebra Rh Rsh] [IsScalarTower R Rh Rsh]
    [IsLocalRing (AdicCompletion (maximalIdeal R) R)]
    [IsLocalRing (AdicCompletion (maximalIdeal Rh) Rh)]
    (e : AdicCompletion (maximalIdeal R) R ≃+* AdicCompletion (maximalIdeal Rh) Rh)
    (he : ∀ x : R, e (algebraMap R _ x) = algebraMap Rh _ (algebraMap R Rh x)) :
    let Rhat := AdicCompletion (maximalIdeal R) R
    let Rhhat := AdicCompletion (maximalIdeal Rh) Rh
    let Rshhat := AdicCompletion (maximalIdeal Rsh) Rsh
    let algRhRhat : Algebra Rh Rhat :=
       (e.symm.toRingHom.comp (algebraMap Rh Rhhat)).toAlgebra
    letI : Algebra Rh Rhat := algRhRhat
    ∃ hRhatMapLocal : IsLocalHom (algebraMap R Rhat),
      letI : IsLocalHom (algebraMap R Rhat) := hRhatMapLocal
      ∃ algKhat : Algebra (ResidueField Rhat) κsep,
      letI : Algebra (ResidueField Rhat) κsep := algKhat
      (∀ x : ResidueField R,
        algebraMap (ResidueField Rhat) κsep
            (ResidueField.map (algebraMap R Rhat) x) =
          algebraMap (ResidueField R) κsep x) ∧
      IsSepClosure (ResidueField Rhat) κsep ∧
      ∃ hTensorLocal : IsLocalRing (Rhat ⊗[Rh] Rsh),
      letI : IsLocalRing (Rhat ⊗[Rh] Rsh) := hTensorLocal
      IsHenselization Rhat κsep (Rhat ⊗[Rh] Rsh) ∧
      ∃ ef : AdicCompletion (maximalIdeal (Rhat ⊗[Rh] Rsh))
          (Rhat ⊗[Rh] Rsh) ≃+* Rshhat,
        ∀ x : Rsh,
          ef (algebraMap (Rhat ⊗[Rh] Rsh)
              (AdicCompletion (maximalIdeal (Rhat ⊗[Rh] Rsh))
                (Rhat ⊗[Rh] Rsh))
              (Algebra.TensorProduct.includeRight x)) =
            algebraMap Rsh Rshhat x := by
  let C := AdicCompletion (maximalIdeal R) R
  let D := AdicCompletion (maximalIdeal Rh) Rh
  let : Algebra Rh C := (e.symm.toRingHom.comp (algebraMap Rh D)).toAlgebra
  let E : C ≃ₐ[Rh] D := AlgEquiv.ofRingEquiv (f := e)
    (fun x ↦ e.apply_symm_apply (algebraMap Rh D x))
  have : IsScalarTower R Rh C := IsScalarTower.of_algebraMap_eq fun r ↦
    e.injective ((he r).trans (e.apply_symm_apply _).symm)
  have : IsLocalHom (algebraMap Rh C) := by
    change IsLocalHom ((e.symm : D →+* C).comp (algebraMap Rh D))
    infer_instance
  have hfg := (maximalIdeal R).fg_of_isNoetherianRing
  have hR : IsLocalHom (algebraMap R C) := AdicCompletion.algebraMap_isLocalHom_of_fg hfg
  have : IsAdicComplete (maximalIdeal C) C := AdicCompletion.isAdicComplete_of_fg hfg
  have : HenselianLocalRing C := henselianLocalRing_of_isAdicComplete_maximalIdeal C
  obtain ⟨aK, hK, hsep, hT, hhT⟩ := exists_algebra_isHenselization_tensorProduct R C Rh Rsh κsep
    (AdicCompletion.residueField_map_bijective_of_fg hfg)
  refine ⟨hR, aK, hK, hsep, hT, hhT, ?_⟩
  have hB : (maximalIdeal Rh).map (algebraMap Rh Rsh) = maximalIdeal Rsh := by
    rw [← IsHenselization.map_maximalIdeal (R := R) (L := ResidueField R) (Rh := Rh),
      Ideal.map_map, ← IsScalarTower.algebraMap_eq R Rh Rsh]
    exact IsHenselization.map_maximalIdeal (R := R) (L := κsep) (Rh := Rsh)
  exact completion_tensor_equiv (maximalIdeal Rh).fg_of_isNoetherianRing hB
    (map_includeRight_maximalIdeal hB (map_maximalIdeal_completion_eq e)
      (IsHenselization.map_maximalIdeal (R := C) (L := κsep) (Rh := C ⊗[Rh] Rsh))) E

/-- A local ring is Noetherian if and only if its henselization is, if and only if its strict
henselization is. In that case the latter two rings have complete Noetherian local completions;
completion does not change the henselization, both completion maps are flat, the map from the
completed ring to the completed strict henselization is formally smooth, strict henselization
commutes with base change to the completion, and completing once more gives the completed strict
henselization. -/
@[stacks 06LJ, ega "IV 18.6.6" "(iv), (v)", ega "IV 18.8.8" "(iv)"]
theorem isNoetherianRing_iff_henselizations_and_completion_properties.{u, v, w}
    (R Rh Rsh : Type u)
    [CommRing R] [IsLocalRing R]
    [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [CommRing Rsh] [IsLocalRing Rsh] [Algebra R Rsh]
    (κsep : Type v) [Field κsep] [Algebra (ResidueField R) κsep]
    [IsSepClosure (ResidueField R) κsep]
    [IsHenselization R (ResidueField R) Rh]
    [IsHenselization R κsep Rsh] :
    let Rhat := AdicCompletion (maximalIdeal R) R
    let Rhhat := AdicCompletion (maximalIdeal Rh) Rh
    let Rshhat := AdicCompletion (maximalIdeal Rsh) Rsh
    ((IsNoetherianRing R ↔ IsNoetherianRing Rh) ∧
      (IsNoetherianRing R ↔ IsNoetherianRing Rsh)) ∧
    (∀ [Algebra Rh Rsh] [IsScalarTower R Rh Rsh]
      [IsLocalHom (algebraMap Rh Rsh)], IsNoetherianRing R →
      ∃ (hRhatLocal : IsLocalRing Rhat)
        (hRhhatLocal : IsLocalRing Rhhat)
        (hRshhatLocal : IsLocalRing Rshhat),
      letI : IsLocalRing Rhat := hRhatLocal
      letI : IsLocalRing Rhhat := hRhhatLocal
      letI : IsLocalRing Rshhat := hRshhatLocal
      IsNoetherianRing Rhhat ∧ IsNoetherianRing Rshhat ∧
      IsAdicComplete (maximalIdeal Rhhat) Rhhat ∧
      IsAdicComplete (maximalIdeal Rshhat) Rshhat ∧
      ∃ e : Rhat ≃+* Rhhat,
        (∀ x : R, e (algebraMap R Rhat x) =
          algebraMap Rh Rhhat (algebraMap R Rh x)) ∧
        RingHom.Flat (algebraMap Rh Rhhat) ∧
        RingHom.Flat (algebraMap Rsh Rshhat) ∧
        (∃ f : Rhat →+* Rshhat,
          (∀ x : R, f (algebraMap R Rhat x) =
            algebraMap Rsh Rshhat (algebraMap R Rsh x)) ∧
          (letI : TopologicalSpace Rhat := (maximalIdeal Rhat).adicTopology
           letI : IsTopologicalRing Rhat :=
             (maximalIdeal Rhat).nonarchimedean.toIsTopologicalRing
           letI : IsLinearTopology Rhat Rhat := (maximalIdeal Rhat).isLinearTopology
           letI : TopologicalSpace Rshhat := (maximalIdeal Rshhat).adicTopology
           letI : IsTopologicalRing Rshhat :=
             (maximalIdeal Rshhat).nonarchimedean.toIsTopologicalRing
           letI : IsLinearTopology Rshhat Rshhat := (maximalIdeal Rshhat).isLinearTopology
           IsFormallySmooth.{w} f)) ∧
        (let algRhRhat : Algebra Rh Rhat :=
            (e.symm.toRingHom.comp (algebraMap Rh Rhhat)).toAlgebra
         letI : Algebra Rh Rhat := algRhRhat
         ∃ hRhatMapLocal : IsLocalHom (algebraMap R Rhat),
           letI : IsLocalHom (algebraMap R Rhat) := hRhatMapLocal
           ∃ algKhat : Algebra (ResidueField Rhat) κsep,
           letI : Algebra (ResidueField Rhat) κsep := algKhat
           (∀ x : ResidueField R,
             algebraMap (ResidueField Rhat) κsep
                 (ResidueField.map (algebraMap R Rhat) x) =
               algebraMap (ResidueField R) κsep x) ∧
           IsSepClosure (ResidueField Rhat) κsep ∧
           ∃ hTensorLocal : IsLocalRing (Rhat ⊗[Rh] Rsh),
           letI : IsLocalRing (Rhat ⊗[Rh] Rsh) := hTensorLocal
           IsHenselization Rhat κsep (Rhat ⊗[Rh] Rsh) ∧
           ∃ ef : AdicCompletion (maximalIdeal (Rhat ⊗[Rh] Rsh))
               (Rhat ⊗[Rh] Rsh) ≃+* Rshhat,
             ∀ x : Rsh,
               ef (algebraMap (Rhat ⊗[Rh] Rsh)
                   (AdicCompletion (maximalIdeal (Rhat ⊗[Rh] Rsh))
                     (Rhat ⊗[Rh] Rsh))
                   (Algebra.TensorProduct.includeRight x)) =
                 algebraMap Rsh Rshhat x)) := by
  refine ⟨noetherian_henselizations R Rh Rsh κsep, ?_⟩
  intro alg tower localMap hR
  have : IsNoetherianRing R := hR
  obtain ⟨hRh, hRhLocal, hRshLocal, hRhNoeth, hRshNoeth, hRhComplete, hRshComplete,
    hRhFlat, e, he⟩ := henselization_completion_initial_properties
      (R := R) (Rh := Rh) (Rsh := Rsh) κsep
  obtain ⟨hRsh, hRshFlat⟩ := strictHenselization_noetherian_and_completion_flat
    (R := R) (Rh := Rh) (Rsh := Rsh) κsep
  have : IsNoetherianRing Rh := hRh
  have : IsNoetherianRing Rsh := hRsh
  let := hRhLocal
  let := hRshLocal
  let : IsLocalRing (AdicCompletion (maximalIdeal R) R) := inferInstance
  refine ⟨inferInstance, hRhLocal, hRshLocal, hRhNoeth, hRshNoeth,
    hRhComplete, hRshComplete, e, he, hRhFlat, hRshFlat, ?_, ?_⟩
  · have := IsHenselization.isLocalHom (R := R) (L := κsep) (Rh := Rsh)
    let F := adicCompletionMap (algebraMap R Rsh)
      (maximalIdeal R) (maximalIdeal Rsh) (map_maximalIdeal_le _)
    refine ⟨F, RingHom.congr_fun (completionMap_comp_algebraMap (algebraMap R Rsh)
      (maximalIdeal R) (maximalIdeal Rsh) (map_maximalIdeal_le _)), ?_⟩
    · have hsm := (henselization_formallyEtale_and_isFormallySmooth.{u, v, w, w, w}
        R Rh Rsh κsep).2.2.2.2.2.2
      convert (formallySmooth_completionMap (maximalIdeal R) (maximalIdeal Rsh)
        (maximalIdeal R).fg_of_isNoetherianRing (maximalIdeal Rsh).fg_of_isNoetherianRing
        (algebraMap R Rsh) (map_maximalIdeal_le _) hsm) using 1
      · exact congrArg Ideal.adicTopology
          (AdicCompletion.maximalIdeal_eq_map_of_fg (maximalIdeal R).fg_of_isNoetherianRing)
      · exact congrArg Ideal.adicTopology
          (AdicCompletion.maximalIdeal_eq_map_of_fg (maximalIdeal Rsh).fg_of_isNoetherianRing)
  · exact isHenselization_completion_tensorProduct R Rh Rsh κsep e he

end

end

section

section

open IsLocalRing

open scoped TensorProduct

/-- Noetherianity is equivalent for a local ring and either of its independently specified
henselizations. The comparison map between the henselizations is unnecessary here. -/
theorem isNoetherianRing_iff_henselizations.{u, v}
    (R Rh Rsh : Type u)
    [CommRing R] [IsLocalRing R]
    [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [CommRing Rsh] [IsLocalRing Rsh] [Algebra R Rsh]
    (κsep : Type v) [Field κsep] [Algebra (ResidueField R) κsep]
    [IsSepClosure (ResidueField R) κsep]
    [IsHenselization R (ResidueField R) Rh]
    [IsHenselization R κsep Rsh] :
    (IsNoetherianRing R ↔ IsNoetherianRing Rh) ∧
      (IsNoetherianRing R ↔ IsNoetherianRing Rsh) :=
  (isNoetherianRing_iff_henselizations_and_completion_properties.{u, v, u}
    R Rh Rsh κsep).1

end

end

end
