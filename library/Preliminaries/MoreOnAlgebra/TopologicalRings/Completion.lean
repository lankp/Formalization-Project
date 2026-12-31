/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/FormallySmooth/TopologicalRings/Completion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.AdicLifting
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicCompletionComparison
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicCriterion
public import Preliminaries.Tags.StacksAttribute

/-!
# Formally smooth maps of topological rings: adic completion

## References

* [Stacks Project, Tag 07ED](https://stacks.math.columbia.edu/tag/07ED)
-/

@[expose] public section

/-! ### Formal smoothness and completion -/

section

open scoped Topology Uniformity

open Filter Set Function

open UniformSpace

namespace DCAG.FormallySmooth.TopologicalRings

/-- A ring homomorphism from `R` with the `I`-adic topology to a discrete ring is continuous
if and only if its kernel contains a power of `I`. -/
theorem continuous_ringHom_to_discrete_iff
    {R A : Type*} [CommRing R] (I : Ideal R)
    [CommRing A] [TopologicalSpace A] [DiscreteTopology A] (f : R →+* A) :
    @Continuous R A I.adicTopology _ f ↔ ∃ n : ℕ, I ^ n ≤ RingHom.ker f := by
  let : TopologicalSpace R := I.adicTopology
  constructor
  · intro hf
    have hker : (RingHom.ker f : Set R) ∈ nhds (0 : R) := by
      change f ⁻¹' {0} ∈ nhds (0 : R)
      exact hf.continuousAt.preimage_mem_nhds (by simp)
    simpa [SetLike.coe_subset_coe] using I.hasBasis_nhds_zero_adic.mem_iff.mp hker
  · rintro ⟨n, hn⟩
    apply continuous_of_continuousAt_zero f
    rw [continuousAt_def, map_zero]
    intro s hs
    have hzero : (0 : A) ∈ s := mem_of_mem_nhds hs
    refine I.hasBasis_nhds_zero_adic.mem_iff.mpr ⟨n, trivial, ?_⟩
    intro x hx
    simpa [show f x = 0 from hn hx] using hzero

/-- A ring homomorphism is continuous for the `I`-adic and `J`-adic topologies if and only if
the preimage of every power of `J` contains a power of `I`. -/
theorem continuous_ringHom_adic_iff
    {R S : Type*} [CommRing R] [CommRing S] (I : Ideal R) (J : Ideal S)
    (f : R →+* S) :
    @Continuous R S I.adicTopology J.adicTopology f ↔
      ∀ n : ℕ, ∃ k : ℕ, I ^ k ≤ (J ^ n).comap f := by
  let : TopologicalSpace R := I.adicTopology
  let : TopologicalSpace S := J.adicTopology
  constructor
  · intro h
    have ht := (I.hasBasis_nhds_zero_adic.tendsto_iff
      J.hasBasis_nhds_zero_adic).mp (by simpa [ContinuousAt] using h.continuousAt (x := 0))
    intro n
    obtain ⟨k, -, hk⟩ := ht n trivial
    exact ⟨k, hk⟩
  · intro h
    apply continuous_of_continuousAt_zero f
    rw [ContinuousAt, map_zero]
    apply (I.hasBasis_nhds_zero_adic.tendsto_iff J.hasBasis_nhds_zero_adic).mpr
    intro n _
    obtain ⟨k, hk⟩ := h n
    exact ⟨k, trivial, hk⟩

end DCAG.FormallySmooth.TopologicalRings

open DCAG.FormallySmooth.TopologicalRings

/-- The extension of a continuous ring map to the completion restricts to it on the ring. -/
private theorem extensionHom_comp_coeRingHom
    {R A : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
    [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [CompleteSpace A] [T0Space A] (f : R →+* A) (hf : Continuous f) :
    (Completion.extensionHom f hf).comp Completion.coeRingHom = f :=
  RingHom.ext (Completion.extensionHom_coe f hf)

private theorem continuous_extensionHom_adic
    {R A : Type*} [CommRing R] (I : Ideal R)
    [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [DiscreteTopology A] [CompleteSpace A] [T0Space A] :
    letI : WithIdeal R := ⟨I⟩
    ∀ (f : R →+* A) (hf : Continuous f),
    let Ihat : Ideal (Completion R) := I.map Completion.coeRingHom
    @Continuous (Completion R) A Ihat.adicTopology _
      (Completion.extensionHom f hf) := by
  let : WithIdeal R := ⟨I⟩
  intro f hf
  let Ihat : Ideal (Completion R) := I.map Completion.coeRingHom
  obtain ⟨k, hk⟩ := (continuous_ringHom_to_discrete_iff I f).mp hf
  apply (continuous_ringHom_to_discrete_iff Ihat (Completion.extensionHom f hf)).mpr
  refine ⟨k, ?_⟩
  rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
  intro x hx
  change Completion.extensionHom f hf x = 0
  rw [Completion.extensionHom_coe]
  exact hk hx

private theorem completion_sub_coe_mem_adic_pow
    {R : Type*} [CommRing R] (I : Ideal R) (hI : I.FG) :
    letI : WithIdeal R := ⟨I⟩
    ∀ (x : Completion R) (n : ℕ),
      ∃ r : R, x - Completion.coeRingHom r ∈
        (I.map Completion.coeRingHom) ^ n := by
  let : WithIdeal R := ⟨I⟩
  let e := AdicCompletionBridge.adicCompletionRingEquiv I (by rfl : IsAdic I)
  have her (r : R) : e (Completion.coeRingHom r) = AdicCompletion.of I R r := by
    change e (↑r : Completion R) = AdicCompletion.of I R r
    exact AdicCompletionBridge.adicCompletionRingEquiv_coe I (by rfl : IsAdic I) r
  have he : e.toRingHom.comp Completion.coeRingHom =
      (algebraMap R (AdicCompletion I R)) :=
    RingHom.ext fun r ↦ (her r).trans (AdicCompletion.algebraMap_apply I r).symm
  intro x n
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective (I ^ n • (⊤ : Submodule R R))
    ((e x).val n)
  refine ⟨r, ?_⟩
  have hker : e x - AdicCompletion.of I R r ∈
      (AdicCompletion.eval I R n).ker := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero, AdicCompletion.eval_of]
    exact hr.symm
  have hsmul : e x - AdicCompletion.of I R r ∈
      I ^ n • (⊤ : Submodule R (AdicCompletion I R)) := by
    rwa [AdicCompletion.pow_smul_top_eq_ker_eval hI]
  have hmap : e x - AdicCompletion.of I R r ∈
      Ideal.map (algebraMap R (AdicCompletion I R)) (I ^ n) := by
    rwa [← Submodule.restrictScalars_mem R, ← Ideal.smul_top_eq_map]
  have hmap' : e (x - Completion.coeRingHom r) ∈
      Ideal.map e.toRingHom ((I.map Completion.coeRingHom) ^ n) := by
    rwa [map_sub, her, ← Ideal.map_pow, Ideal.map_map, he]
  obtain ⟨y, hy, hye⟩ := (Ideal.mem_map_of_equiv e _).mp hmap'
  exact (show x - Completion.coeRingHom r = y from e.injective hye.symm) ▸ hy

/-- The canonical completion map is continuous for the extended ideal topology. -/
theorem UniformSpace.Completion.continuous_coeRingHom_adic
    {R : Type*} [CommRing R] (I : Ideal R) :
    letI : WithIdeal R := ⟨I⟩
    @Continuous R (Completion R) I.adicTopology
      (I.map Completion.coeRingHom).adicTopology Completion.coeRingHom := by
  let : WithIdeal R := ⟨I⟩
  refine (continuous_ringHom_adic_iff I (I.map Completion.coeRingHom)
    Completion.coeRingHom).mpr fun n ↦ ⟨n, fun r hr ↦ ?_⟩
  change Completion.coeRingHom r ∈ (I.map Completion.coeRingHom) ^ n
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem Completion.coeRingHom hr

private theorem ringHom_ext_adic_completion
    {R A : Type*} [CommRing R] [CommRing A]
    [TopologicalSpace A] [DiscreteTopology A]
    (I : Ideal R) (hI : I.FG) :
    letI : WithIdeal R := ⟨I⟩
    ∀ (g h : Completion R →+* A),
      @Continuous (Completion R) A
        (I.map Completion.coeRingHom).adicTopology _ g →
      @Continuous (Completion R) A
        (I.map Completion.coeRingHom).adicTopology _ h →
      g.comp Completion.coeRingHom = h.comp Completion.coeRingHom →
      g = h := by
  let : WithIdeal R := ⟨I⟩
  intro g h hg hh hcomp
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨k, hk⟩ := (continuous_ringHom_to_discrete_iff
    (I.map Completion.coeRingHom) g).mp hg
  obtain ⟨l, hl⟩ := (continuous_ringHom_to_discrete_iff
    (I.map Completion.coeRingHom) h).mp hh
  obtain ⟨r, hr⟩ := completion_sub_coe_mem_adic_pow I hI x (max k l)
  have hg0 : g (x - Completion.coeRingHom r) = 0 :=
    hk ((Ideal.pow_le_pow_right (le_max_left k l)) hr)
  have hh0 : h (x - Completion.coeRingHom r) = 0 :=
    hl ((Ideal.pow_le_pow_right (le_max_right k l)) hr)
  have hgr : g x = g (Completion.coeRingHom r) := sub_eq_zero.mp (by rwa [← map_sub])
  have hhr : h x = h (Completion.coeRingHom r) := sub_eq_zero.mp (by rwa [← map_sub])
  rw [hgr, hhr]
  exact DFunLike.congr_fun hcomp r

/-- The induced completion map is continuous for the extended ideal topologies. -/
theorem UniformSpace.Completion.continuous_mapRingHom_adic
    {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal R) (J : Ideal S) (f : R →+* S)
    (hf : @Continuous R S I.adicTopology J.adicTopology f) :
    letI : WithIdeal R := ⟨I⟩
    letI : WithIdeal S := ⟨J⟩
    @Continuous (Completion R) (Completion S)
      (I.map Completion.coeRingHom).adicTopology
      (J.map Completion.coeRingHom).adicTopology
      (Completion.mapRingHom f hf) := by
  let : WithIdeal R := ⟨I⟩
  let : WithIdeal S := ⟨J⟩
  let Ihat : Ideal (Completion R) := I.map Completion.coeRingHom
  let Jhat : Ideal (Completion S) := J.map Completion.coeRingHom
  let fhat : Completion R →+* Completion S := Completion.mapRingHom f hf
  have hfactor : fhat.comp Completion.coeRingHom =
      Completion.coeRingHom.comp f := RingHom.ext (Completion.mapRingHom_coe hf)
  apply (continuous_ringHom_adic_iff Ihat Jhat fhat).mpr
  intro n
  obtain ⟨k, hk⟩ := (continuous_ringHom_adic_iff I J f).mp hf n
  refine ⟨k, (Ideal.map_le_iff_le_comap).mp ?_⟩
  calc
    Ideal.map fhat (Ihat ^ k) =
        Ideal.map (fhat.comp Completion.coeRingHom) (I ^ k) := by
          rw [← Ideal.map_pow, Ideal.map_map]
    _ = Ideal.map (Completion.coeRingHom.comp f) (I ^ k) := by rw [hfactor]
    _ = Ideal.map Completion.coeRingHom (Ideal.map f (I ^ k)) := by
          rw [Ideal.map_map]
    _ ≤ Ideal.map Completion.coeRingHom (J ^ n) :=
          Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr hk)
    _ = Jhat ^ n := Ideal.map_pow Completion.coeRingHom J n

/-- A local homomorphism induces a local homomorphism on maximal ideal completions. -/
theorem UniformSpace.Completion.isLocalHom_mapRingHom {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S]
    (hR : (IsLocalRing.maximalIdeal R).FG) (hS : (IsLocalRing.maximalIdeal S).FG)
    (f : R →+* S) [IsLocalHom f]
    (hf : @Continuous R S (IsLocalRing.maximalIdeal R).adicTopology
      (IsLocalRing.maximalIdeal S).adicTopology f) :
    letI : WithIdeal R := ⟨IsLocalRing.maximalIdeal R⟩
    letI : WithIdeal S := ⟨IsLocalRing.maximalIdeal S⟩
    IsLocalHom (Completion.mapRingHom f hf) := by
  let : WithIdeal R := ⟨IsLocalRing.maximalIdeal R⟩
  let : WithIdeal S := ⟨IsLocalRing.maximalIdeal S⟩
  let := UniformSpace.Completion.isLocalRing hR
  let := UniformSpace.Completion.isLocalRing hS
  apply ((IsLocalRing.local_hom_TFAE (Completion.mapRingHom f hf)).out 3 1).mp
  rw [UniformSpace.Completion.maximalIdeal_eq_map hR,
    UniformSpace.Completion.maximalIdeal_eq_map hS,
    Ideal.map_map]
  have hfactor : (Completion.mapRingHom f hf).comp Completion.coeRingHom =
      Completion.coeRingHom.comp f := RingHom.ext (Completion.mapRingHom_coe hf)
  rw [hfactor, ← Ideal.map_map]
  exact Ideal.map_mono (IsLocalRing.map_maximalIdeal_le f)

private theorem discrete_ideal_quotient
    {A : Type*} [CommRing A] [TopologicalSpace A] [DiscreteTopology A]
    (K : Ideal A) : DiscreteTopology (A ⧸ K) :=
  QuotientAddGroup.discreteTopology (isOpen_discrete (K : Set A))

/-- A continuous map from an adic ring to a discrete ring extends to the completion. -/
private theorem exists_extension_of_discreteTopology
    {R D : Type*} [CommRing R] [CommRing D] [TopologicalSpace D] [DiscreteTopology D]
    (I : Ideal R) :
    letI : WithIdeal R := ⟨I⟩
    ∀ g : R →+* D, Continuous g → ∃ G : Completion R →+* D,
      @Continuous (Completion R) D (I.map Completion.coeRingHom).adicTopology _ G ∧
        G.comp Completion.coeRingHom = g := by
  let : WithIdeal R := ⟨I⟩
  intro g hg
  rcases @DiscreteTopology.eq_bot D _ _ with rfl
  let : UniformSpace D := ⊥
  exact ⟨Completion.extensionHom g hg, continuous_extensionHom_adic I g hg,
    extensionHom_comp_coeRingHom g hg⟩

private theorem formallySmoothTop_target_completion_iff.{u, v, w}
    {R : Type v} {S : Type w} [CommRing R] [CommRing S]
    (I : Ideal R) (J : Ideal S) (hJ : J.FG) (f : R →+* S)
    (_hf : @Continuous R S I.adicTopology J.adicTopology f) :
    letI : WithIdeal R := ⟨I⟩
    letI : WithIdeal S := ⟨J⟩
    let Jhat : Ideal (Completion S) := J.map Completion.coeRingHom
    letI : TopologicalSpace (Completion S) := Jhat.adicTopology
    letI : IsTopologicalRing (Completion S) := Jhat.nonarchimedean.toIsTopologicalRing
    RingHom.FormallySmoothTop.{u} f ↔
      RingHom.FormallySmoothTop.{u} (Completion.coeRingHom.comp f) := by
  let : WithIdeal R := ⟨I⟩
  let : WithIdeal S := ⟨J⟩
  let Jhat : Ideal (Completion S) := J.map Completion.coeRingHom
  let : TopologicalSpace (Completion S) := Jhat.adicTopology
  let : IsTopologicalRing (Completion S) := Jhat.nonarchimedean.toIsTopologicalRing
  have hcoe : Continuous (Completion.coeRingHom : S →+* Completion S) :=
    UniformSpace.Completion.continuous_coeRingHom_adic J
  constructor
  · intro hs A _ _ _ K hK fa hfa gbar hgbar hcomm
    obtain ⟨g, hg, hgf, hπg⟩ := hs A K hK fa hfa
      (gbar.comp Completion.coeRingHom) (hgbar.comp hcoe) hcomm
    have : DiscreteTopology (A ⧸ K) := discrete_ideal_quotient K
    obtain ⟨G, hG, hGg⟩ := exists_extension_of_discreteTopology J g hg
    refine ⟨G, hG, ?_, ringHom_ext_adic_completion J hJ _ _ ((continuous_of_discreteTopology :
      Continuous (Ideal.Quotient.mk K : A →+* A ⧸ K)).comp hG) hgbar ?_⟩
    · rw [← RingHom.comp_assoc, hGg, hgf]
    · rw [RingHom.comp_assoc, hGg, hπg]
  · intro hs A _ _ _ K hK fa hfa gbar hgbar hcomm
    have : DiscreteTopology (A ⧸ K) := discrete_ideal_quotient K
    obtain ⟨b, hb, hbg⟩ := exists_extension_of_discreteTopology J gbar hgbar
    obtain ⟨g, hg, hgf, hπg⟩ := hs A K hK fa hfa b hb (by rw [← RingHom.comp_assoc, hbg, hcomm])
    exact ⟨g.comp Completion.coeRingHom, hg.comp hcoe, hgf,
      by rw [← RingHom.comp_assoc, hπg, hbg]⟩

private theorem formallySmoothTop_source_completion_iff.{u, v, w}
    {R : Type v} {T : Type w} [CommRing R] [CommRing T]
    [TopologicalSpace T] [IsTopologicalRing T]
    (I : Ideal R) (hI : I.FG) :
    letI : WithIdeal R := ⟨I⟩
    let Ihat : Ideal (Completion R) := I.map Completion.coeRingHom
    letI : TopologicalSpace (Completion R) := Ihat.adicTopology
    letI : IsTopologicalRing (Completion R) := Ihat.nonarchimedean.toIsTopologicalRing
    ∀ (F : Completion R →+* T), Continuous F →
      (RingHom.FormallySmoothTop.{u} (F.comp Completion.coeRingHom) ↔
        RingHom.FormallySmoothTop.{u} F) := by
  let : WithIdeal R := ⟨I⟩
  let Ihat : Ideal (Completion R) := I.map Completion.coeRingHom
  let : TopologicalSpace (Completion R) := Ihat.adicTopology
  let : IsTopologicalRing (Completion R) := Ihat.nonarchimedean.toIsTopologicalRing
  change ∀ (F : Completion R →+* T), Continuous F →
    (RingHom.FormallySmoothTop.{u} (F.comp Completion.coeRingHom) ↔ RingHom.FormallySmoothTop.{u} F)
  intro F hF
  have hcoe : Continuous (Completion.coeRingHom : R →+* Completion R) :=
    UniformSpace.Completion.continuous_coeRingHom_adic I
  constructor
  · intro hs A _ _ _ K hK fa hfa gbar hgbar hcomm
    obtain ⟨g, hg, hgf, hπg⟩ := hs A K hK (fa.comp Completion.coeRingHom) (hfa.comp hcoe) gbar hgbar
      (congrArg (fun q : Completion R →+* A ⧸ K ↦ q.comp Completion.coeRingHom) hcomm)
    exact ⟨g, hg, ringHom_ext_adic_completion I hI (g.comp F) fa (hg.comp hF) hfa hgf, hπg⟩
  · intro hs A _ _ _ K hK fa hfa gbar hgbar hcomm
    have : DiscreteTopology (A ⧸ K) := discrete_ideal_quotient K
    obtain ⟨G, hG, hGf⟩ := exists_extension_of_discreteTopology I fa hfa
    obtain ⟨g, hg, hgf, hπg⟩ := hs A K hK G hG gbar hgbar
      (ringHom_ext_adic_completion I hI _ _ (hgbar.comp hF) ((continuous_of_discreteTopology :
        Continuous (Ideal.Quotient.mk K : A →+* A ⧸ K)).comp hG)
        (by rw [RingHom.comp_assoc, RingHom.comp_assoc, hGf, hcomm]))
    exact ⟨g, hg, by rw [← RingHom.comp_assoc, hgf, hGf], hπg⟩

/-- Formal smoothness of a continuous homomorphism of adic rings is unchanged
by completing the target, or by completing both source and target. -/
@[stacks 07ED,
  ega "0 19.3.6" "adic top., f.g. ideals",
  ega "0 19.9.4" "a) <=> b) <=> c)",
  ega "IV 17.5.3" "d) ⇔ d')"]
theorem isFormallySmooth_iff_adicCompletion.{u, v, w}
    {R : Type v} {S : Type w} [CommRing R] [CommRing S]
    (m : Ideal R) (n : Ideal S) (hm : m.FG) (hn : n.FG) (f : R →+* S)
    (hf : @Continuous R S m.adicTopology n.adicTopology f) :
    letI : WithIdeal R := ⟨m⟩
    letI : WithIdeal S := ⟨n⟩
    let mhat : Ideal (Completion R) := m.map Completion.coeRingHom
    let nhat : Ideal (Completion S) := n.map Completion.coeRingHom
    let fhat : Completion R →+* Completion S := Completion.mapRingHom f hf
    let toShat : R →+* Completion S := Completion.coeRingHom.comp f
    letI : TopologicalSpace (Completion R) := mhat.adicTopology
    letI : IsTopologicalRing (Completion R) := mhat.nonarchimedean.toIsTopologicalRing
    letI : IsLinearTopology (Completion R) (Completion R) := mhat.isLinearTopology
    letI : TopologicalSpace (Completion S) := nhat.adicTopology
    letI : IsTopologicalRing (Completion S) := nhat.nonarchimedean.toIsTopologicalRing
    letI : IsLinearTopology (Completion S) (Completion S) := nhat.isLinearTopology
    (IsFormallySmooth.{u} f ↔ IsFormallySmooth.{u} toShat) ∧
      (IsFormallySmooth.{u} toShat ↔ IsFormallySmooth.{u} fhat) := by
  let : WithIdeal R := ⟨m⟩
  let : WithIdeal S := ⟨n⟩
  let mhat : Ideal (Completion R) := m.map Completion.coeRingHom
  let nhat : Ideal (Completion S) := n.map Completion.coeRingHom
  let fhat : Completion R →+* Completion S := Completion.mapRingHom f hf
  let toShat : R →+* Completion S := Completion.coeRingHom.comp f
  let : TopologicalSpace (Completion R) := mhat.adicTopology
  let : IsTopologicalRing (Completion R) := mhat.nonarchimedean.toIsTopologicalRing
  let : IsLinearTopology (Completion R) (Completion R) := mhat.isLinearTopology
  let : TopologicalSpace (Completion S) := nhat.adicTopology
  let : IsTopologicalRing (Completion S) := nhat.nonarchimedean.toIsTopologicalRing
  let : IsLinearTopology (Completion S) (Completion S) := nhat.isLinearTopology
  have hto : Continuous toShat := (UniformSpace.Completion.continuous_coeRingHom_adic n).comp hf
  have hfhat : Continuous fhat := UniformSpace.Completion.continuous_mapRingHom_adic m n f hf
  have hfactor : fhat.comp Completion.coeRingHom = toShat :=
    RingHom.ext (Completion.mapRingHom_coe hf)
  have htarget : RingHom.FormallySmoothTop.{u} f ↔ RingHom.FormallySmoothTop.{u} toShat :=
    formallySmoothTop_target_completion_iff m n hn f hf
  have hsource : RingHom.FormallySmoothTop.{u} toShat ↔ RingHom.FormallySmoothTop.{u} fhat := by
    simpa only [hfactor] using
      (formallySmoothTop_source_completion_iff m hm fhat hfhat :
        RingHom.FormallySmoothTop.{u} (fhat.comp Completion.coeRingHom) ↔
          RingHom.FormallySmoothTop.{u} fhat)
  change (Continuous f ∧ RingHom.FormallySmoothTop.{u} f ↔
      Continuous toShat ∧ RingHom.FormallySmoothTop.{u} toShat) ∧
    (Continuous toShat ∧ RingHom.FormallySmoothTop.{u} toShat ↔
      Continuous fhat ∧ RingHom.FormallySmoothTop.{u} fhat)
  exact ⟨⟨fun h ↦ ⟨hto, htarget.mp h.2⟩, fun h ↦ ⟨hf, htarget.mpr h.2⟩⟩,
    ⟨fun h ↦ ⟨hfhat, hsource.mp h.2⟩, fun h ↦ ⟨hto, hsource.mpr h.2⟩⟩⟩

end
