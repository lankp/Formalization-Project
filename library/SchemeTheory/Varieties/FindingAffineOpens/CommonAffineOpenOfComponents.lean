/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/FindingAffineOpens/CommonAffineOpenOfComponents.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.IsDirectedColimit
public import Preliminaries.SheavesOfModules.PresheafUnitStalk
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.LimitsOfSchemes.AffineFromSurjectiveUniversallyClosed
public import SchemeTheory.LimitsOfSchemes.Perfect.Limits
public import SchemeTheory.MorphismsOfSchemes.FiniteCoproduct
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Basic
public import SchemeTheory.Varieties.Defs.AvoidingPrimes

/-!
# A finite set of points contained in affine opens of the components

Let `X` be a scheme with finitely many irreducible components and let `T` be a finite set of points
of `X`. If the points of `T` on each irreducible component lie in an affine open of the component
with its reduced structure, then `T` lies in an affine open of `X`.

## Main results

* `AlgebraicGeometry.exists_isAffineOpen_containing_of_components`: the common affine open.

## References

* [Stacks Project, Tag 09NM](https://stacks.math.columbia.edu/tag/09NM)
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u v

namespace AlgebraicGeometry

/-- If the images of finitely many closed immersions from affine schemes cover a scheme, in the
sense that the morphism from the coproduct is surjective, then the scheme is affine. -/
private theorem isAffine_of_surjective_sigmaDesc_of_isClosedImmersion
    {ι : Type v} [Finite ι] {W : Scheme.{u}} {Z : ι → Scheme.{u}}
    (q : ∀ i, Z i ⟶ W) [∀ i, IsAffine (Z i)] [∀ i, IsClosedImmersion (q i)]
    [Surjective (Sigma.desc q)] : IsAffine W :=
  have : IsFinite (Sigma.desc q) := AlgebraicGeometry.isFinite_sigmaDesc
  DCAG.AffineFromUniversallyClosed.isAffine_of_surjective_universallyClosed (Sigma.desc q)

/-- A point of an affine scheme lies in the standard open of `f` if and only if `f` is not in the
prime ideal of the point. -/
private lemma mem_basicOpen_iff_not_mem_primeIdeal {S : Scheme.{u}}
    (hTop : IsAffineOpen (⊤ : S.Opens))
    (x : S) (f : Γ(S, ⊤)) :
    x ∈ S.basicOpen f ↔
      f ∉ (hTop.primeIdealOf ⟨x, trivial⟩).asIdeal := by
  have key : hTop.primeIdealOf ⟨x, trivial⟩ ∈ hTop.fromSpec ⁻¹ᵁ S.basicOpen f ↔
      x ∈ S.basicOpen f :=
    iff_of_eq (congrArg (· ∈ S.basicOpen f) (hTop.fromSpec_primeIdealOf ⟨x, trivial⟩))
  rw [← key, hTop.fromSpec_preimage_basicOpen]
  exact Iff.rfl

/-- A point of an affine scheme lies in the zero locus of an ideal if and only if its prime ideal
contains the ideal. -/
private lemma mem_zeroLocus_iff_ideal_le_prime {S : Scheme.{u}}
    (hTop : IsAffineOpen (⊤ : S.Opens))
    (I : Ideal Γ(S, ⊤)) (x : S) :
    x ∈ S.zeroLocus (U := ⊤) I ↔
      I ≤ (hTop.primeIdealOf ⟨x, trivial⟩).asIdeal := by
  rw [Scheme.mem_zeroLocus_iff (X := S) (U := ⊤) (↑I)]
  exact ⟨fun hx f hf ↦ not_not.mp fun hn ↦
      hx f hf ((mem_basicOpen_iff_not_mem_primeIdeal hTop x f).2 hn),
    fun hle f hf hx ↦ (mem_basicOpen_iff_not_mem_primeIdeal hTop x f).1 hx (hle hf)⟩

/-- Finitely many points of an affine scheme outside the zero locus of an ideal `I` lie in the
standard open of some lift of any class modulo `I`. -/
private lemma exists_lift_subset_basicOpen_of_finite {S : Scheme.{u}} [IsAffine S]
    (I : Ideal Γ(S, ⊤)) (T : Set S) (hT : T.Finite)
    (hTI : ∀ x ∈ T, x ∉ S.zeroLocus (U := ⊤) I) (c : Γ(S, ⊤) ⧸ I) :
    ∃ f : Γ(S, ⊤), Ideal.Quotient.mk I f = c ∧ T ⊆ S.basicOpen f := by
  have hTop : IsAffineOpen (⊤ : S.Opens) := isAffineOpen_top S
  let : Fintype T := hT.fintype
  let e := Fintype.equivFin T
  obtain ⟨f, hf, hq⟩ := Ideal.exists_lift_avoiding_primes I
    (fun i ↦ (hTop.primeIdealOf ⟨(e.symm i).1, trivial⟩).asIdeal) (fun _ ↦ inferInstance)
    (fun i hle ↦ hTI _ (e.symm i).2 ((mem_zeroLocus_iff_ideal_le_prime hTop I _).2 hle)) c
  exact ⟨f, hq, fun x hx ↦
    (mem_basicOpen_iff_not_mem_primeIdeal hTop x f).2 (by simpa using hf (e ⟨x, hx⟩))⟩

/-- A finite subset of an open `O` of an affine scheme lies in a standard open contained in `O`. -/
private lemma exists_basicOpen_containing_finite_subset
    {S : Scheme.{u}} (hS : IsAffine S) (T : Set S) (hT : T.Finite)
    (O : S.Opens) (hTO : T ⊆ O) :
    ∃ f : Γ(S, ⊤), T ⊆ S.basicOpen f ∧ S.basicOpen f ≤ O := by
  obtain ⟨I, hI⟩ := (S.eq_zeroLocus_of_isClosed_of_isAffine (O : Set S)ᶜ).mp O.2.isClosed_compl
  obtain ⟨f, hq, hf⟩ := exists_lift_subset_basicOpen_of_finite I T hT (fun x hx h ↦ by
    rw [← hI] at h
    exact h (hTO hx)) 0
  refine ⟨f, hf, fun x hx ↦ not_not.mp fun hxO ↦ ?_⟩
  exact (Scheme.mem_zeroLocus_iff (X := S) (U := ⊤) (↑I) x).mp (by rwa [← hI]) f
    (Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hq)) hx

/-- Let `j : C ⟶ U` be a closed immersion into an affine scheme, let `T` be a finite set of points
of `U`, and let `s` be a function on `C` that does not vanish at the points over `T`. Then `s` is
the restriction of a function on `U` that does not vanish at the points of `T`. -/
private lemma exists_section_extending_finite_nonvanishing
    {C U : Scheme.{u}} (j : C ⟶ U) [IsClosedImmersion j] (hU : IsAffine U)
    (T : Set U) (hT : T.Finite) (s : Γ(C, ⊤))
    (hOn : ∀ x ∈ T, ∀ y : C, j y = x → y ∈ C.basicOpen s) :
    ∃ g : Γ(U, ⊤), j.appTop g = s ∧ T ⊆ U.basicOpen g := by
  classical
  have : IsAffine C := isAffine_of_isAffineHom j
  obtain ⟨g₀, hg₀⟩ := j.app_surjective ⊤ (isAffineOpen_top U) s
  let I : Ideal Γ(U, ⊤) := RingHom.ker j.appTop.hom
  have hRange : Set.range j = U.zeroLocus (U := ⊤) I := by
    calc
      Set.range j = closure (Set.range j) :=
        j.isClosedEmbedding.isClosed_range.closure_eq.symm
      _ = j.ker.support := (Scheme.Hom.support_ker j).symm
      _ = U.zeroLocus (U := ⊤) I :=
        congrArg (fun K : U.IdealSheafData ↦ (K.support : Set U)) (Scheme.ker_of_isAffine j)
  obtain ⟨g, hgquot, hgAvoid⟩ := exists_lift_subset_basicOpen_of_finite I
    {x | x ∈ T ∧ x ∉ Set.range j} (hT.subset fun _ hx ↦ hx.1)
    (fun x hx h ↦ hx.2 (by rwa [hRange]))
    (Ideal.Quotient.mk I g₀)
  have hmap : j.appTop g = s := by
    refine (sub_eq_zero.mp ?_ : j.appTop g = j.appTop g₀).trans hg₀
    rw [← RingHom.map_sub]
    exact RingHom.mem_ker.mp ((Ideal.Quotient.mk_eq_mk_iff_sub_mem g g₀).mp hgquot)
  refine ⟨g, hmap, fun x hxT ↦ ?_⟩
  by_cases hxj : x ∈ Set.range j
  · obtain ⟨y, rfl⟩ := hxj
    change y ∈ j ⁻¹ᵁ U.basicOpen g
    rw [j.preimage_basicOpen_top, hmap]
    exact hOn (j y) hxT y rfl
  · exact hgAvoid ⟨hxT, hxj⟩

/-- For a closed embedding `f : A → Y` and an open embedding `u : A' → A`, the image of the
complement of `A'` is closed in `Y`. -/
private lemma isClosed_range_diff_open {A A' Y : Type*} [TopologicalSpace A]
    [TopologicalSpace A']
    [TopologicalSpace Y] (f : A → Y) (hf : Topology.IsClosedEmbedding f)
    (u : A' → A) (hu : Topology.IsOpenEmbedding u) :
    IsClosed (Set.range f \ Set.range (f ∘ u)) := by
  rw [Set.range_comp, ← Set.image_compl_eq_range_sdiff_image hf.injective]
  exact hf.isClosedMap _ hu.isOpen_range.isClosed_compl

/-- The lift of `g` through an open immersion `f` agrees with `g` after applying `f`. -/
private lemma apply_lift_eq {X Y U : Scheme.{u}} (f : U ⟶ Y) [IsOpenImmersion f] (g : X ⟶ Y)
    (h : Set.range g ⊆ Set.range f) (z : X) : f (IsOpenImmersion.lift f g h z) = g z :=
  congrArg (fun k : X ⟶ Y ↦ k z) (IsOpenImmersion.lift_fac f g h)

/-- The lift of a preimmersion into an open subscheme is a closed immersion once its range is
closed. -/
private lemma isClosedImmersion_lift_of_isClosed_range {A W : Scheme.{u}} (O : W.Opens)
    (a : A ⟶ W) [IsPreimmersion a] (h : Set.range a ⊆ Set.range O.ι)
    (hc : IsClosed (Set.range (IsOpenImmersion.lift O.ι a h))) :
    IsClosedImmersion (IsOpenImmersion.lift O.ι a h) := by
  have : IsPreimmersion (IsOpenImmersion.lift O.ι a h ≫ O.ι) := by
    rw [IsOpenImmersion.lift_fac]
    infer_instance
  have : IsPreimmersion (IsOpenImmersion.lift O.ι a h) := IsPreimmersion.of_comp _ O.ι
  exact IsClosedImmersion.of_isPreimmersion _ hc

/-- Let the image of an injective map `i : O → W` be the union of the images of `f` and `g`, let `f`
factor as `i ∘ a`, and let `S` contain the image of `f` and meet the image of `g` only inside that
of `f`. Then the image of `a` is the preimage of `S`. -/
private lemma range_lift_eq_preimage {A B O W : Type*}
    (a : A → O) (i : O → W) (f : A → W) (g : B → W) (S : Set W)
    (hi : Function.Injective i) (hfac : i ∘ a = f)
    (hO : Set.range i = Set.range f ∪ Set.range g)
    (hfs : Set.range f ⊆ S) (hcompat : Set.range g ∩ S ⊆ Set.range f) :
    Set.range a = i ⁻¹' S := by
  rw [← Set.preimage_image_eq (Set.range a) hi, ← Set.range_comp, hfac]
  refine Set.Subset.antisymm (fun _ hx ↦ hfs hx) fun x hx ↦ ?_
  have hxO : i x ∈ Set.range f ∪ Set.range g := by
    rw [← hO]
    exact ⟨x, rfl⟩
  exact hxO.elim id fun hx' ↦ hcompat ⟨hx', hx⟩

/-- A scheme covered set theoretically by the images of finitely many closed immersions from
affine schemes is affine. -/
private theorem isAffine_of_isClosedImmersion_of_forall_exists
    {ι : Type v} [Finite ι] {W : Scheme.{u}} {Z : ι → Scheme.{u}}
    (q : ∀ i, Z i ⟶ W) [∀ i, IsAffine (Z i)] [∀ i, IsClosedImmersion (q i)]
    (hq : ∀ x, ∃ i y, q i y = x) : IsAffine W := by
  have : Surjective (Sigma.desc q) := ⟨fun x ↦ by
    obtain ⟨i, y, rfl⟩ := hq x
    exact ⟨Sigma.ι Z i y, congrArg (fun k : Z i ⟶ W ↦ k y) (Sigma.ι_comp_desc q i)⟩⟩
  exact isAffine_of_surjective_sigmaDesc_of_isClosedImmersion q

/-- A finite set of points of an affine scheme whose images avoid a closed set lies in a standard
open whose image avoids it. -/
private lemma exists_basicOpen_forall_not_mem {A W : Scheme.{u}} [IsAffine A] (a : A ⟶ W)
    {T K : Set W} (hT : (a ⁻¹' T).Finite) (hK : IsClosed K)
    (hTK : ∀ x, a x ∈ T → a x ∉ K) :
    ∃ s : Γ(A, ⊤), a ⁻¹' T ⊆ A.basicOpen s ∧ ∀ x ∈ A.basicOpen s, a x ∉ K := by
  obtain ⟨s, hsT, hsK⟩ := exists_basicOpen_containing_finite_subset inferInstance (a ⁻¹' T) hT
    ⟨(a ⁻¹' K)ᶜ, (hK.preimage a.continuous).isOpen_compl⟩ hTK
  exact ⟨s, hsT, fun x hx ↦ hsK hx⟩

/-- If a commuting square surjects onto the pairs of points with equal images, and opens `E` and `H`
of the two sources have the same preimage in it, then the part of the image of `E` over the second
morphism lies in the image of `H`. -/
private lemma range_ι_comp_inter_range_subset {A B P W : Scheme.{u}} (a : A ⟶ W) (b : B ⟶ W)
    (pA : P ⟶ A) (pB : P ⟶ B) (hab : ∀ x y, a x = b y → ∃ z, pA z = x ∧ pB z = y)
    {E : A.Opens} {H : B.Opens} (hEH : pA ⁻¹ᵁ E = pB ⁻¹ᵁ H) :
    Set.range (E.ι ≫ a) ∩ Set.range b ⊆ Set.range (H.ι ≫ b) := by
  rintro _ ⟨⟨x, rfl⟩, y, hy⟩
  obtain ⟨z, hz, rfl⟩ := hab x.1 y hy.symm
  have hzH : z ∈ pA ⁻¹ᵁ E := show pA z ∈ E from hz ▸ x.2
  rw [hEH] at hzH
  exact ⟨⟨pB z, hzH⟩, hy⟩

/-- Given a standard open of an open `V` of the source of a closed immersion `g`, a standard
open of an affine scheme `A` over the same target can be chosen so that the two standard opens
have the same points over each other. -/
private lemma exists_basicOpen_range_compat {A B W : Scheme.{u}} [IsAffine A] (a : A ⟶ W)
    (g : B ⟶ W) [IsClosedImmersion g] (V : B.Opens)
    (hag : Set.range a ∩ Set.range g ⊆ Set.range (V.ι ≫ g)) (s : Γ(V.toScheme, ⊤))
    {T : Set W} (hT : (a ⁻¹' T).Finite) (hTs : (V.ι ≫ g) ⁻¹' T ⊆ V.toScheme.basicOpen s) :
    ∃ r : Γ(A, ⊤), a ⁻¹' T ⊆ A.basicOpen r ∧
      Set.range ((A.basicOpen r).ι ≫ a) ∩ Set.range g ⊆
        Set.range ((V.toScheme.basicOpen s).ι ≫ V.ι ≫ g) ∧
      Set.range ((V.toScheme.basicOpen s).ι ≫ V.ι ≫ g) ∩ Set.range a ⊆
        Set.range ((A.basicOpen r).ι ≫ a) := by
  let P : Scheme := pullback a g
  let pA : P ⟶ A := pullback.fst a g
  let pB : P ⟶ B := pullback.snd a g
  have hpair (z : P) : a (pA z) = g (pB z) :=
    congrArg (fun k : P ⟶ W ↦ k z) (pullback.condition (f := a) (g := g))
  let e : P ⟶ V.toScheme := IsOpenImmersion.lift V.ι pB (by
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, hw⟩ := hag ⟨⟨pA z, hpair z⟩, ⟨pB z, rfl⟩⟩
    exact ⟨w, g.isClosedEmbedding.injective hw⟩)
  have he (z : P) : V.ι (e z) = pB z := apply_lift_eq V.ι pB _ z
  have hp (z : P) : a (pA z) = (V.ι ≫ g) (e z) :=
    (hpair z).trans (congrArg (⇑g) (he z)).symm
  have hab (x : A) (y : V.toScheme) (h : a x = (V.ι ≫ g) y) : ∃ z, pA z = x ∧ e z = y := by
    obtain ⟨z, hzA, hzB⟩ :=
      Scheme.Pullback.exists_preimage_pullback (f := a) (g := g) x (V.ι y) h
    exact ⟨z, hzA, V.ι.isOpenEmbedding.injective ((he z).trans hzB)⟩
  have : IsAffine P := isAffine_of_isAffineHom pA
  have hsP (x : A) (hx : x ∈ a ⁻¹' T) (y : P) (hy : pA y = x) : y ∈ P.basicOpen (e.appTop s) := by
    rw [← e.preimage_basicOpen_top]
    exact hTs (show (V.ι ≫ g) (e y) ∈ T from hp y ▸ hy ▸ hx)
  obtain ⟨r, hrEq, hrT⟩ :=
    exists_section_extending_finite_nonvanishing pA inferInstance _ hT (e.appTop s) hsP
  have hEH : pA ⁻¹ᵁ A.basicOpen r = e ⁻¹ᵁ V.toScheme.basicOpen s := by
    rw [pA.preimage_basicOpen_top, e.preimage_basicOpen_top, hrEq]
  refine ⟨r, hrT, fun x hx ↦ ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hx.1
    exact range_ι_comp_inter_range_subset a (V.ι ≫ g) pA e hab hEH
      ⟨hx.1, hag ⟨⟨y.1, hy⟩, hx.2⟩⟩
  · exact range_ι_comp_inter_range_subset (V.ι ≫ g) a e pA
      (fun x y h ↦ (hab y x h.symm).imp fun _ h ↦ h.symm) hEH.symm

/-- The lift of `a` into an open `O` covered by the images of `a` and `b` is a closed immersion
when the image of `a` is cut out by a closed set that the image of `b` meets only inside it. -/
private lemma isClosedImmersion_lift_of_range_eq {A B W : Scheme.{u}} (O : W.Opens)
    (a : A ⟶ W) (b : B ⟶ W) [IsPreimmersion a] {S : Set W} (hS : IsClosed S)
    (hO : Set.range O.ι = Set.range a ∪ Set.range b) (haS : Set.range a ⊆ S)
    (hbS : Set.range b ∩ S ⊆ Set.range a) (h : Set.range a ⊆ Set.range O.ι) :
    IsClosedImmersion (IsOpenImmersion.lift O.ι a h) := by
  have hr := range_lift_eq_preimage (IsOpenImmersion.lift O.ι a h) O.ι a b S
    O.ι.isOpenEmbedding.injective (funext (apply_lift_eq O.ι a h)) hO haS hbS
  refine isClosedImmersion_lift_of_isClosed_range O a h ?_
  rw [hr]
  exact hS.preimage O.ι.continuous

/-- Two affine schemes immersed into `W`, with images open in two closed sets covering `W` and
agreeing over each other, have an affine open union of images. -/
private lemma exists_isAffineOpen_eq_range_union {A B W : Scheme.{u}} (a : A ⟶ W)
    (b : B ⟶ W) [IsAffine A] [IsAffine B] [IsPreimmersion a] [IsPreimmersion b]
    {Sa Sb : Set W} (hSa : IsClosed Sa) (hSb : IsClosed Sb) (hcover : Sa ∪ Sb = Set.univ)
    (haS : Set.range a ⊆ Sa) (hbS : Set.range b ⊆ Sb)
    (ha : IsClosed (Sa \ Set.range a)) (hb : IsClosed (Sb \ Set.range b))
    (hab : Set.range a ∩ Sb ⊆ Set.range b) (hba : Set.range b ∩ Sa ⊆ Set.range a) :
    ∃ O : W.Opens, IsAffineOpen O ∧ (O : Set W) = Set.range a ∪ Set.range b := by
  have hOcomp : (Set.range a ∪ Set.range b)ᶜ = (Sa \ Set.range a) ∪ (Sb \ Set.range b) := by
    ext y
    constructor
    · intro hy
      rcases (hcover ▸ Set.mem_univ y : y ∈ Sa ∪ Sb) with hya | hyb
      exacts [Or.inl ⟨hya, fun h ↦ hy (Or.inl h)⟩, Or.inr ⟨hyb, fun h ↦ hy (Or.inr h)⟩]
    · rintro (⟨hya, hna⟩ | ⟨hyb, hnb⟩) (h | h)
      exacts [hna h, hna (hba ⟨h, hya⟩), hnb (hab ⟨h, hyb⟩), hnb h]
  let O : W.Opens := ⟨Set.range a ∪ Set.range b, by
    rw [← compl_compl (Set.range a ∪ Set.range b), hOcomp]
    exact (ha.union hb).isOpen_compl⟩
  have hO : Set.range O.ι = Set.range a ∪ Set.range b := Scheme.Opens.range_ι O
  have hA : Set.range a ⊆ Set.range O.ι := hO ▸ Set.subset_union_left
  have hB : Set.range b ⊆ Set.range O.ι := hO ▸ Set.subset_union_right
  have := isClosedImmersion_lift_of_range_eq O a b hSa hO haS hba hA
  have := isClosedImmersion_lift_of_range_eq O b a hSb (hO.trans (Set.union_comm _ _)) hbS hab hB
  let Z : Bool → Scheme := fun i ↦ if i then B else A
  let q : ∀ i, Z i ⟶ O.toScheme
    | false => IsOpenImmersion.lift O.ι a hA
    | true => IsOpenImmersion.lift O.ι b hB
  have : ∀ i, IsAffine (Z i) := by rintro (_ | _) <;> dsimp [Z] <;> infer_instance
  have : ∀ i, IsClosedImmersion (q i) := by rintro (_ | _) <;> dsimp [q] <;> assumption
  refine ⟨O, isAffine_of_isClosedImmersion_of_forall_exists q fun x ↦ ?_, rfl⟩
  obtain ⟨z, hz⟩ | ⟨z, hz⟩ : O.ι x ∈ Set.range a ∪ Set.range b := x.2
  · exact ⟨false, z, O.ι.isOpenEmbedding.injective
      ((apply_lift_eq O.ι a hA z).trans hz)⟩
  · exact ⟨true, z, O.ι.isOpenEmbedding.injective
      ((apply_lift_eq O.ι b hB z).trans hz)⟩

/-- Let `f` and `g` be closed immersions, and let affine opens `U` and `V` of their sources contain
the points over a finite set `T`. They can be shrunk, keeping these points, such that the image of
the first over `g` lies in that of `V`, and the image of the second over `f` in that of the
first. -/
private lemma exists_shrink_of_two_closed {A B W : Scheme.{u}} (f : A ⟶ W) (g : B ⟶ W)
    [IsClosedImmersion f] [IsClosedImmersion g] {T : Set W} (hT : T.Finite)
    (U : A.Opens) (hU : IsAffineOpen U) (hTU : T ∩ Set.range f ⊆ Set.range (U.ι ≫ f))
    (V : B.Opens) (hV : IsAffineOpen V) (hTV : T ∩ Set.range g ⊆ Set.range (V.ι ≫ g)) :
    ∃ (r : Γ(U.toScheme, ⊤)) (s : Γ(V.toScheme, ⊤)),
      (U.ι ≫ f) ⁻¹' T ⊆ U.toScheme.basicOpen r ∧ (V.ι ≫ g) ⁻¹' T ⊆ V.toScheme.basicOpen s ∧
      Set.range ((U.toScheme.basicOpen r).ι ≫ U.ι ≫ f) ∩ Set.range g ⊆ Set.range (V.ι ≫ g) ∧
      Set.range ((V.toScheme.basicOpen s).ι ≫ V.ι ≫ g) ∩ Set.range f ⊆
        Set.range ((U.toScheme.basicOpen r).ι ≫ U.ι ≫ f) := by
  have : IsAffine U.toScheme := hU
  have : IsAffine V.toScheme := hV
  obtain ⟨r, hr, hr'⟩ := exists_basicOpen_forall_not_mem (U.ι ≫ f)
    (hT.preimage (U.ι ≫ f).injective.injOn) (K := Set.range g \ Set.range (V.ι ≫ g))
    (isClosed_range_diff_open g g.isClosedEmbedding V.ι V.ι.isOpenEmbedding)
    fun x hx hxK ↦ hxK.2 (hTV ⟨hx, hxK.1⟩)
  let F : U.toScheme.Opens := U.toScheme.basicOpen r
  obtain ⟨s, hs, hs'⟩ := exists_basicOpen_forall_not_mem (V.ι ≫ g)
    (hT.preimage (V.ι ≫ g).injective.injOn) (K := Set.range f \ Set.range (F.ι ≫ U.ι ≫ f))
    (isClosed_range_diff_open f f.isClosedEmbedding (F.ι ≫ U.ι) (F.ι ≫ U.ι).isOpenEmbedding)
    fun x hx hxK ↦ by
      obtain ⟨y, hy⟩ := hTU ⟨hx, hxK.1⟩
      exact hxK.2 ⟨⟨y, hr (by rwa [Set.mem_preimage, hy])⟩, hy⟩
  refine ⟨r, s, hr, hs, ?_, ?_⟩
  · rintro _ ⟨⟨x, rfl⟩, hxg⟩
    exact not_not.mp fun hxb ↦ hr' x.1 x.2 ⟨hxg, hxb⟩
  · rintro _ ⟨⟨x, rfl⟩, hxf⟩
    exact not_not.mp fun hxa ↦ hs' x.1 x.2 ⟨hxf, hxa⟩

/-- Let `W` be the union of the images of two closed immersions, and let `T` be a finite set of
points. If the part of `T` in each image lies in an affine open of the source, then `T` lies in an
affine open of `W`. -/
private lemma exists_affineOpen_of_two_closed_cover
    {A B W : Scheme.{u}} (f : A ⟶ W) (g : B ⟶ W)
    [IsClosedImmersion f] [IsClosedImmersion g]
    (hcover : Set.range f ∪ Set.range g = Set.univ)
    {T : Set W} (hT : T.Finite)
    (U : A.Opens) (hU : IsAffineOpen U)
    (hTU : T ∩ Set.range f ⊆ Set.range (U.ι ≫ f))
    (V : B.Opens) (hV : IsAffineOpen V)
    (hTV : T ∩ Set.range g ⊆ Set.range (V.ι ≫ g)) :
    ∃ O : W.Opens, IsAffineOpen O ∧ T ⊆ O := by
  obtain ⟨t, s, hF, hH, hFg, hHf⟩ := exists_shrink_of_two_closed f g hT U hU hTU V hV hTV
  let F : U.toScheme.Opens := U.toScheme.basicOpen t
  let H : V.toScheme.Opens := V.toScheme.basicOpen s
  have : IsAffine F.toScheme := (show IsAffineOpen (⊤ : U.toScheme.Opens) from
    have : IsAffine U.toScheme := hU; isAffineOpen_top _).basicOpen t
  have : IsAffine H.toScheme := (show IsAffineOpen (⊤ : V.toScheme.Opens) from
    have : IsAffine V.toScheme := hV; isAffineOpen_top _).basicOpen s
  obtain ⟨r, hrT, hEg, hHE⟩ := exists_basicOpen_range_compat (F.ι ≫ U.ι ≫ f) g V hFg s
    (hT.preimage (F.ι ≫ U.ι ≫ f).injective.injOn) hH
  let E : F.toScheme.Opens := F.toScheme.basicOpen r
  have : IsAffine E.toScheme := (isAffineOpen_top F.toScheme).basicOpen r
  obtain ⟨O, hO, hOeq⟩ := exists_isAffineOpen_eq_range_union (E.ι ≫ F.ι ≫ U.ι ≫ f)
    (H.ι ≫ V.ι ≫ g)
    f.isClosedEmbedding.isClosed_range g.isClosedEmbedding.isClosed_range hcover
    (fun _ ⟨z, hz⟩ ↦ ⟨U.ι (F.ι (E.ι z)), hz⟩) (fun _ ⟨z, hz⟩ ↦ ⟨V.ι (H.ι z), hz⟩)
    (isClosed_range_diff_open f f.isClosedEmbedding (E.ι ≫ F.ι ≫ U.ι)
      (E.ι ≫ F.ι ≫ U.ι).isOpenEmbedding)
    (isClosed_range_diff_open g g.isClosedEmbedding (H.ι ≫ V.ι) (H.ι ≫ V.ι).isOpenEmbedding)
    hEg fun x hx ↦ hHE ⟨hx.1, by obtain ⟨y, hy⟩ := hHf hx; exact ⟨y, hy⟩⟩
  refine ⟨O, hO, fun x hx ↦ hOeq ▸ ?_⟩
  rcases (hcover ▸ Set.mem_univ x : x ∈ Set.range f ∪ Set.range g) with hxf | hxg
  · obtain ⟨y, rfl⟩ := hTU ⟨hx, hxf⟩
    exact Or.inl ⟨⟨⟨y, hF hx⟩, hrT hx⟩, rfl⟩
  · obtain ⟨y, rfl⟩ := hTV ⟨hx, hxg⟩
    exact Or.inr ⟨⟨y, hH hx⟩, rfl⟩

/-- The inclusion of closed subschemes `V(J) ⟶ V(I)` has image the preimage of `V(J)`. -/
private lemma range_inclusion_eq_preimage {X : Scheme.{u}} {I J : X.IdealSheafData}
    (h : I ≤ J) :
    Set.range (Scheme.IdealSheafData.inclusion h) =
      I.subschemeι ⁻¹' Set.range J.subschemeι := by
  rw [← Scheme.IdealSheafData.inclusion_subschemeι h]
  change _ = I.subschemeι ⁻¹' Set.range (I.subschemeι ∘ Scheme.IdealSheafData.inclusion h)
  rw [Set.range_comp, Set.preimage_image_eq _ I.subschemeι.injective]

/-- The inductive step: affine opens of the reduced induced subschemes on `Z₁` and `Z₂`
containing the relevant points of `T` give one on `Z₂ ⊔ Z₁`. -/
private lemma exists_isAffineOpen_subscheme_of_eq_sup {X : Scheme.{u}} {T : Set X}
    (hT : T.Finite) (Z Z₁ Z₂ : Closeds X) (hZ : Z = Z₂ ⊔ Z₁)
    (U : (Scheme.IdealSheafData.vanishingIdeal Z₁).subscheme.Opens) (hU : IsAffineOpen U)
    (hUT : {y | (Scheme.IdealSheafData.vanishingIdeal Z₁).subschemeι y ∈ T} ⊆ U)
    (V : (Scheme.IdealSheafData.vanishingIdeal Z₂).subscheme.Opens) (hV : IsAffineOpen V)
    (hVT : T ∩ (Z₂ : Set X) ⊆
      Set.range (V.ι ≫ (Scheme.IdealSheafData.vanishingIdeal Z₂).subschemeι)) :
    ∃ O : (Scheme.IdealSheafData.vanishingIdeal Z).subscheme.Opens, IsAffineOpen O ∧
      {y | (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι y ∈ T} ⊆ O := by
  subst hZ
  have h₁ := Scheme.IdealSheafData.vanishingIdeal_antimono (le_sup_right : Z₁ ≤ Z₂ ⊔ Z₁)
  have h₂ := Scheme.IdealSheafData.vanishingIdeal_antimono (le_sup_left : Z₂ ≤ Z₂ ⊔ Z₁)
  let qN := (Scheme.IdealSheafData.vanishingIdeal (Z₂ ⊔ Z₁)).subschemeι
  let f := Scheme.IdealSheafData.inclusion h₁
  let g := Scheme.IdealSheafData.inclusion h₂
  have hcover : Set.range f ∪ Set.range g = Set.univ := by
    rw [range_inclusion_eq_preimage, range_inclusion_eq_preimage, ← Set.preimage_union,
      Scheme.IdealSheafData.range_subschemeι_vanishingIdeal,
      Scheme.IdealSheafData.range_subschemeι_vanishingIdeal, ← Closeds.coe_sup, sup_comm Z₁ Z₂,
      ← Scheme.IdealSheafData.range_subschemeι_vanishingIdeal (Z₂ ⊔ Z₁), Set.preimage_range]
  have hTU : qN ⁻¹' T ∩ Set.range f ⊆ Set.range (U.ι ≫ f) := by
    rintro _ ⟨hyT, z, rfl⟩
    have hpoint : qN (f z) = (Scheme.IdealSheafData.vanishingIdeal Z₁).subschemeι z :=
      congrArg (fun k : (Scheme.IdealSheafData.vanishingIdeal Z₁).subscheme ⟶ X ↦ k z)
        (Scheme.IdealSheafData.inclusion_subschemeι h₁)
    exact ⟨⟨z, hUT (Set.mem_ofPred.mpr (hpoint ▸ hyT))⟩, rfl⟩
  have hTV : qN ⁻¹' T ∩ Set.range g ⊆ Set.range (V.ι ≫ g) := by
    rintro _ ⟨hyT, z, rfl⟩
    have hpoint : qN (g z) = (Scheme.IdealSheafData.vanishingIdeal Z₂).subschemeι z :=
      congrArg (fun k : (Scheme.IdealSheafData.vanishingIdeal Z₂).subscheme ⟶ X ↦ k z)
        (Scheme.IdealSheafData.inclusion_subschemeι h₂)
    have hzt : (Scheme.IdealSheafData.vanishingIdeal Z₂).subschemeι z ∈ T := hpoint ▸ hyT
    obtain ⟨v, hv⟩ := hVT
      ⟨hzt, (Scheme.IdealSheafData.range_subschemeι_vanishingIdeal Z₂).subset ⟨z, rfl⟩⟩
    have hvz : V.ι v = z :=
      (Scheme.IdealSheafData.vanishingIdeal Z₂).subschemeι.injective (by simpa using hv)
    exact ⟨v, congrArg (⇑g) hvz⟩
  exact exists_affineOpen_of_two_closed_cover f g hcover (hT.preimage qN.injective.injOn)
    U hU hTU V hV hTV

/-- The image of an affine open under a surjective closed immersion is an affine open. -/
private lemma exists_isAffineOpen_image_of_surjective {X Y : Scheme.{u}} (q : Y ⟶ X)
    [IsClosedImmersion q] (hq : Function.Surjective q) (U : Y.Opens) (hU : IsAffineOpen U) :
    ∃ O : X.Opens, IsAffineOpen O ∧ (O : Set X) = q '' U := by
  have hhomeo : IsHomeomorph q :=
    q.isClosedEmbedding.toHomeomorphOfSurjective hq |>.isHomeomorph
  let O : X.Opens := ⟨q '' U, hhomeo.isOpenMap _ U.2⟩
  refine ⟨O, ?_, rfl⟩
  have : IsAffine U.toScheme := hU
  have hsub : Set.range (U.ι ≫ q) ⊆ Set.range O.ι := by
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨q (U.ι z), U.ι z, z.2, rfl⟩, rfl⟩
  let r : U.toScheme ⟶ O.toScheme := IsOpenImmersion.lift O.ι (U.ι ≫ q) hsub
  have hrange : Set.range r = Set.univ := by
    refine Set.eq_univ_of_forall fun y ↦ ?_
    obtain ⟨z, hz, hzy⟩ : y.1 ∈ q '' U := y.2
    exact ⟨⟨z, hz⟩, O.ι.isOpenEmbedding.injective
      ((apply_lift_eq O.ι (U.ι ≫ q) hsub ⟨z, hz⟩).trans hzy)⟩
  have : IsClosedImmersion r :=
    isClosedImmersion_lift_of_isClosed_range O _ hsub (hrange ▸ isClosed_univ)
  have : Surjective r := ⟨Set.range_eq_univ.mp hrange⟩
  exact DCAG.AffineFromUniversallyClosed.isAffine_of_surjective_universallyClosed r

/-- If the points of a finite set `T` in each of finitely many closed subsets lie in an affine open
of the reduced induced subscheme, then so do the points of `T` in their union. -/
private lemma exists_isAffineOpen_subscheme_finsetSup {X : Scheme.{u}} {T : Set X} (hT : T.Finite)
    {ι : Type*} (Z : ι → Closeds X)
    (h : ∀ i, ∃ U : (Scheme.IdealSheafData.vanishingIdeal (Z i)).subscheme.Opens,
      IsAffineOpen U ∧ T ∩ (Z i : Set X) ⊆
        Set.range (U.ι ≫ (Scheme.IdealSheafData.vanishingIdeal (Z i)).subschemeι))
    (F : Finset ι) :
    ∃ U : (Scheme.IdealSheafData.vanishingIdeal (F.sup Z)).subscheme.Opens, IsAffineOpen U ∧
      {y | (Scheme.IdealSheafData.vanishingIdeal (F.sup Z)).subschemeι y ∈ T} ⊆ U := by
  classical
  induction F using Finset.induction with
  | empty =>
    have : IsAffine (Scheme.IdealSheafData.vanishingIdeal ((∅ : Finset ι).sup Z)).subscheme := by
      simpa using (inferInstance : IsAffine ((⊤ : X.IdealSheafData).subscheme))
    exact ⟨⊤, isAffineOpen_top _, Set.subset_univ _⟩
  | @insert c F hc ih =>
    obtain ⟨U, hU, hUF⟩ := ih
    obtain ⟨V, hV, hVC⟩ := h c
    exact exists_isAffineOpen_subscheme_of_eq_sup hT _ (F.sup Z) (Z c) (by simp) U hU hUF V hV hVC

/-- [Stacks, Tag 09NM]. Let `X` be a scheme with finitely many irreducible components and `T ⊆ X` a
finite set of points. If for every irreducible component `Z` the set `T ∩ Z` is contained in an
affine open of the reduced induced closed subscheme on `Z`, then `T` is contained in an affine open
subscheme of `X`. -/
@[stacks 09NM]
theorem exists_isAffineOpen_containing_of_components
    (X : Scheme.{u}) {T : Set X} (hT : T.Finite)
    (hcomponents : (irreducibleComponents X).Finite)
    (hlocal : ∀ Z : Closeds X, (Z : Set X) ∈ irreducibleComponents X →
      ∃ U : (Scheme.IdealSheafData.vanishingIdeal Z).subscheme.Opens,
        IsAffineOpen U ∧
          T ∩ (Z : Set X) ⊆
            Set.range (U.ι ≫ (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι)) :
    ∃ U : X.Opens, IsAffineOpen U ∧ T ⊆ U := by
  have : Fintype (irreducibleComponents X) := hcomponents.fintype
  let Z (c : irreducibleComponents X) : Closeds X :=
    ⟨c, isClosed_of_mem_irreducibleComponents _ c.2⟩
  obtain ⟨U, hU, hUT⟩ :=
    exists_isAffineOpen_subscheme_finsetSup hT Z (fun c ↦ hlocal (Z c) c.2) Finset.univ
  have hsurj : Function.Surjective
      (Scheme.IdealSheafData.vanishingIdeal (Finset.univ.sup Z)).subschemeι := fun x ↦ by
    change x ∈ Set.range _
    obtain ⟨c, hc, hxc⟩ : x ∈ ⋃₀ irreducibleComponents X := by
      rw [sUnion_irreducibleComponents]
      exact Set.mem_univ x
    rw [Scheme.IdealSheafData.range_subschemeι_vanishingIdeal]
    exact Finset.le_sup (f := Z) (Finset.mem_univ ⟨c, hc⟩) hxc
  obtain ⟨O, hO, hOU⟩ := exists_isAffineOpen_image_of_surjective _ hsurj U hU
  refine ⟨O, hO, fun x hx ↦ ?_⟩
  obtain ⟨y, rfl⟩ := hsurj x
  exact hOU.ge ⟨y, hUT hx, rfl⟩

end AlgebraicGeometry

end
