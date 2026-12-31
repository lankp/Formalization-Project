/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjBridge/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistChain.MY
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBridge.SectionRing
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The rings of sections of a graded algebra over the affine opens

Let `A = ⨁_{n ≥ 0} A_n` be a commutative graded `𝒪_S`-algebra with quasi-coherent parts `A_n`, a
`SheafGradedAlgebra` ([Stacks, Tag 01NN]). Restriction between opens is a homomorphism of the graded
rings of sections, and for `U` affine and `f ∈ 𝒪_S(U)` the graded ring over `D(f)` is the
localization at `f` of the graded ring over `U`. This is the form of the algebra from which the
relative `Proj` is constructed.

## Main definitions

* `resPiece`: the restriction of homogeneous sections of degree `n` to a smaller open.
* `resRingHom`: the restriction between the graded rings of sections, as a ring homomorphism.
* `res`: the restriction between the graded rings of sections, as a homomorphism of graded rings.
* `toGradedAlgebra`: the quasi-coherent graded algebra given by the graded rings of sections of `A`
  over the affine opens.

## Main results

* `isLocalization_strHom`: for an affine open `U` of `S` and `f : 𝒪_S(U)`, the graded ring of
  sections over `D(f)` is the localization of the graded ring of sections over `U` at the image of
  `f`.
* `exists_resPiece_eq`: a homogeneous section over `D(f)`, times a power of `f`, is the restriction
  of a homogeneous section of the same degree over `U`.
* `exists_pow_smul_eq_zero`: a homogeneous section over `U` whose restriction to `D(f)` vanishes is
  killed by a power of `f`.
* `resRingHom_id`: restriction along the identity of an open is the identity.
* `resRingHom_comp`: restriction along a composite of inclusions is the composite of the
  restrictions.
* `resRingHom_strHom`: restriction is compatible with the homomorphisms from the functions on the
  opens.

## References

* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite DirectSum
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange

namespace DCAG.AlgebraicGeometry.RelativeProjBridge

universe u

namespace SheafGradedAlgebra

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S)

/-! ### Restriction -/

/-- The restriction of homogeneous sections of degree `n` to a smaller open. -/
noncomputable def resPiece {U V : S.Opens} (h : U ≤ V) (n : ℕ) :
    A.sectionPieces V n →+ A.sectionPieces U n where
  toFun := (A.piece (n : ℤ)).presheaf.map (homOfLE h).op
  map_zero' := map_zero _
  map_add' := map_add _

/-- The map `resPiece` is the restriction of the presheaf `A_n`. -/
theorem resPiece_apply {U V : S.Opens} (h : U ≤ V) (n : ℕ) (y : A.sectionPieces V n) :
    A.resPiece h n y = (A.piece (n : ℤ)).presheaf.map (homOfLE h).op y := rfl

/-- Restriction of homogeneous sections in two steps is restriction in one step. -/
theorem resPiece_comp {U V W : S.Opens} (hUV : U ≤ V) (hVW : V ≤ W) (n : ℕ)
    (y : A.sectionPieces W n) :
    A.resPiece hUV n (A.resPiece hVW n y) = A.resPiece (hUV.trans hVW) n y :=
  (Functor.map_comp_apply (A.piece (n : ℤ)).presheaf (homOfLE hVW).op (homOfLE hUV).op y).symm

/-- Restriction of homogeneous sections is semilinear over the restriction of functions. -/
theorem resPiece_smul {U V : S.Opens} (h : U ≤ V) (n : ℕ) (r : Γ(S, V))
    (y : A.sectionPieces V n) :
    A.resPiece h n (r • y) = S.presheaf.map (homOfLE h).op r • A.resPiece h n y :=
  (A.piece (n : ℤ)).map_smul (homOfLE h) r y

/-- Restriction in degree `0` sends the unit section to the unit section. -/
theorem resPiece_one {U V : S.Opens} (h : U ≤ V) :
    A.resPiece h 0 (A.one V) = A.one U := A.one_res h

/-- The restriction between the graded rings of sections, as a ring homomorphism. -/
@[stacks 01NN "graded rings of local sections"]
noncomputable def resRingHom {U V : S.Opens} (h : U ≤ V) :
    A.sectionRing V →+* A.sectionRing U :=
  DirectSum.toSemiring (fun n ↦ (DirectSum.of (A.sectionPieces U) n).comp (A.resPiece h n))
    ((congrArg (DirectSum.of (A.sectionPieces U) 0) (A.resPiece_one h)).trans
      (DirectSum.one_def _).symm)
    (fun {i j} a b ↦ by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply]
      rw [DirectSum.of_mul_of]
      exact congrArg (DirectSum.of (A.sectionPieces U) (i + j))
        ((A.mul (i : ℤ) (j : ℤ)).naturality h a b))

/-- On a homogeneous summand, `resRingHom` is restriction of homogeneous sections. -/
@[stacks 01NN "graded rings of local sections"]
theorem resRingHom_of {U V : S.Opens} (h : U ≤ V) {n : ℕ} (y : A.sectionPieces V n) :
    A.resRingHom h (DirectSum.of (A.sectionPieces V) n y) =
      DirectSum.of (A.sectionPieces U) n (A.resPiece h n y) :=
  DirectSum.toSemiring_of _ _ _ n y

/-- Restriction along the identity of an open is the identity. -/
@[stacks 01NN "graded rings of local sections"]
theorem resRingHom_id (U : S.Opens) : A.resRingHom (le_refl U) = RingHom.id _ := by
  refine DirectSum.ringHom_ext fun n y ↦ ?_
  rw [A.resRingHom_of, RingHom.id_apply, A.resPiece_apply,
    show (homOfLE (le_refl U)).op = 𝟙 (op U) from rfl]
  simp

/-- Restriction along a composite of inclusions is the composite of the restrictions. -/
@[stacks 01NN "graded rings of local sections"]
theorem resRingHom_comp {U V W : S.Opens} (hUV : U ≤ V) (hVW : V ≤ W) :
    A.resRingHom (hUV.trans hVW) = (A.resRingHom hUV).comp (A.resRingHom hVW) := by
  refine DirectSum.ringHom_ext fun n y ↦ ?_
  rw [A.resRingHom_of, RingHom.comp_apply, A.resRingHom_of, A.resRingHom_of, A.resPiece_comp]

/-- Restriction is compatible with the homomorphisms from the functions on the opens. -/
@[stacks 01NN "graded rings of local sections"]
theorem resRingHom_strHom {U V : S.Opens} (h : U ≤ V) (r : Γ(S, V)) :
    A.resRingHom h (A.strHom V r) = A.strHom U (S.presheaf.map (homOfLE h).op r) := by
  rw [A.strHom_apply, A.resRingHom_of, A.resPiece_smul, A.resPiece_one, A.strHom_apply]

/-- The homogeneous components of the restriction are the restrictions of the components. -/
theorem resRingHom_apply {U V : S.Opens} (h : U ≤ V) (w : A.sectionRing V) (n : ℕ) :
    A.resRingHom h w n = A.resPiece h n (w n) := by
  induction w using DirectSum.induction_on with
  | zero => simp
  | of m y =>
    rw [A.resRingHom_of, DirectSum.of_apply, DirectSum.of_apply]
    rcases eq_or_ne m n with rfl | hmn
    · simp
    · simp [hmn]
  | add x y hx hy => rw [map_add]; simp [hx, hy]

/-- The restriction between the graded rings of sections, as a homomorphism of graded rings. -/
noncomputable def res {U V : S.Opens} (h : U ≤ V) : A.grading V →+*ᵍ A.grading U where
  __ := A.resRingHom h
  map_mem := fun {_ _} hx ↦ by
    obtain ⟨y, rfl⟩ := hx
    exact ⟨_, (A.resRingHom_of h y).symm⟩

/-! ### Quasi-coherence and the localization property -/

variable {U V : S.Opens}

/-- Let `U` be affine and `V = D(f)`. Every homogeneous section over `V`, times a power of `f`, is
the restriction of one over `U`; and a homogeneous section over `U` which vanishes on `V` is killed
by a power of `f`. -/
private theorem resPiece_localization (A : SheafGradedAlgebra S) (hU : IsAffineOpen U)
    (f : Γ(S, U)) (hV : V = S.basicOpen f) (hVU : V ≤ U) (n : ℕ) :
    (∀ y : A.sectionPieces V n, ∃ (a : A.sectionPieces U n) (k : ℕ),
      S.presheaf.map (homOfLE hVU).op (f ^ k) • y = A.resPiece hVU n a) ∧
    (∀ a : A.sectionPieces U n, A.resPiece hVU n a = 0 → ∃ k : ℕ, f ^ k • a = 0) := by
  let := moduleOfLE (A.piece (n : ℤ)) hVU
  have := isLocalizedModule_restrictₗ (A.piece (n : ℤ)) hU f hV hVU
  refine ⟨fun y ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨⟨a, m⟩, hm⟩ :=
      IsLocalizedModule.surj (Submonoid.powers f) (restrictₗ (A.piece (n : ℤ)) hVU) y
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp m.2
    exact ⟨a, k, by rw [hk]; exact hm⟩
  · obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq
      (S := Submonoid.powers f) (f := restrictₗ (A.piece (n : ℤ)) hVU) (x₁ := a) (x₂ := 0)
      (by rw [map_zero]; exact ha)
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp c.2
    exact ⟨k, by rw [hk]; exact hc.trans (smul_zero _)⟩

/-- A homogeneous section over `D(f)`, times a power of `f`, is the restriction of a homogeneous
section of the same degree over `U`. -/
theorem exists_resPiece_eq (hU : IsAffineOpen U) (f : Γ(S, U)) (hV : V = S.basicOpen f)
    (hVU : V ≤ U) (n : ℕ) (y : A.sectionPieces V n) :
    ∃ (a : A.sectionPieces U n) (k : ℕ),
      S.presheaf.map (homOfLE hVU).op (f ^ k) • y = A.resPiece hVU n a :=
  (resPiece_localization A hU f hV hVU n).1 y

/-- A homogeneous section over `U` whose restriction to `D(f)` vanishes is killed by a power of `f`.
-/
theorem exists_pow_smul_eq_zero (hU : IsAffineOpen U) (f : Γ(S, U))
    (hV : V = S.basicOpen f) (hVU : V ≤ U) (n : ℕ) (a : A.sectionPieces U n)
    (ha : A.resPiece hVU n a = 0) : ∃ k : ℕ, f ^ k • a = 0 :=
  (resPiece_localization A hU f hV hVU n).2 a ha

/-- The components of an element of the graded ring of sections vanish outside a finite set of
degrees. -/
theorem exists_finset_support (w : A.sectionRing U) :
    ∃ s : Finset ℕ, ∀ n, n ∉ s → w n = 0 := by
  induction w using DirectSum.induction_on with
  | zero => exact ⟨∅, fun _ _ ↦ rfl⟩
  | of m y =>
    refine ⟨{m}, fun n hn ↦ ?_⟩
    rw [DirectSum.of_apply, dite_eq_right_iff]
    exact fun hmn ↦ absurd (hmn ▸ Finset.mem_singleton_self m) hn
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    refine ⟨s ∪ t, fun n hn ↦ ?_⟩
    rw [DFinsupp.add_apply, hs n fun hns ↦ hn (Finset.mem_union_left _ hns),
      ht n fun hnt ↦ hn (Finset.mem_union_right _ hnt), add_zero]

/-- An element of the graded ring of sections over `U` whose restriction to `D(f)` vanishes is
killed by the image of a power of `f`. -/
theorem exists_pow_strHom_mul_eq_zero (hU : IsAffineOpen U) (f : Γ(S, U))
    (hV : V = S.basicOpen f) (hVU : V ≤ U) (w : A.sectionRing U)
    (hw : A.resRingHom hVU w = 0) : ∃ k : ℕ, A.strHom U (f ^ k) * w = 0 := by
  have hcomp : ∀ n : ℕ, ∃ k : ℕ, f ^ k • w n = 0 := by
    intro n
    refine A.exists_pow_smul_eq_zero hU f hV hVU n (w n) ?_
    exact (A.resRingHom_apply hVU w n).symm.trans (DFunLike.congr_fun hw n)
  choose κ hκ using hcomp
  obtain ⟨s, hs⟩ := A.exists_finset_support w
  refine ⟨s.sup κ, ?_⟩
  ext n
  rw [A.strHom_mul_apply, DFinsupp.zero_apply]
  by_cases hn : n ∈ s
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := κ) hn)
    rw [hd, pow_add, _root_.mul_comm (f ^ κ n) (f ^ d), mul_smul, hκ n, smul_zero]
  · rw [hs n hn, smul_zero]

/-- For an affine open `U` of `S` and `f : 𝒪_S(U)`, every element of the graded ring of sections
over `D(f)` becomes the restriction of a section over `U` after multiplication by a power of `f`. -/
theorem exists_mul_resRingHom_strHom_pow_eq (hU : IsAffineOpen U) (f : Γ(S, U))
    (hV : V = S.basicOpen f) (hVU : V ≤ U) (z : A.sectionRing V) :
    ∃ (x : A.sectionRing U) (k : ℕ),
      z * A.resRingHom hVU (A.strHom U f ^ k) = A.resRingHom hVU x := by
  induction z using DirectSum.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | of n y =>
    obtain ⟨a, k, hak⟩ := A.exists_resPiece_eq hU f hV hVU n y
    refine ⟨DirectSum.of (A.sectionPieces U) n a, k, ?_⟩
    rw [← map_pow, A.resRingHom_strHom,
      _root_.mul_comm (DirectSum.of (A.sectionPieces V) n y), A.strHom_mul_of, hak,
      A.resRingHom_of]
  | add z w hz hw =>
    obtain ⟨x, k, hk⟩ := hz
    obtain ⟨y, l, hl⟩ := hw
    refine ⟨x * A.strHom U f ^ l + y * A.strHom U f ^ k, k + l, ?_⟩
    rw [map_add, map_mul, map_mul, ← hk, ← hl, pow_add (A.strHom U f) k l, map_mul]
    ring

/-- For an affine open `U` of `S` and `f : 𝒪_S(U)`, the graded ring of sections over `D(f)` is the
localization of the graded ring of sections over `U` at the image of `f`. -/
@[ega "II 3.2.1" "special case"]
theorem isLocalization_strHom (hU : IsAffineOpen U) (f : Γ(S, U))
    (hV : V = S.basicOpen f) (hVU : V ≤ U) :
    letI := (A.resRingHom hVU).toAlgebra
    IsLocalization.Away (A.strHom U f) (A.sectionRing V) := by
  let := (A.resRingHom hVU).toAlgebra
  have halg : ∀ x : A.sectionRing U,
      algebraMap (A.sectionRing U) (A.sectionRing V) x = A.resRingHom hVU x := fun _ ↦ rfl
  have hfu : IsUnit (S.presheaf.map (homOfLE hVU).op f) := by
    subst hV
    exact RingedSpace.isUnit_res_basicOpen _ f
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨y, k, rfl⟩
    rw [halg, map_pow, A.resRingHom_strHom]
    exact (hfu.map (A.strHom V)).pow k
  · intro z
    obtain ⟨x, k, hk⟩ := A.exists_mul_resRingHom_strHom_pow_eq hU f hV hVU z
    exact ⟨⟨x, A.strHom U f ^ k, k, rfl⟩, by rw [halg, halg]; exact hk⟩
  · intro x y hxy
    rw [halg, halg] at hxy
    obtain ⟨k, hk⟩ := A.exists_pow_strHom_mul_eq_zero hU f hV hVU (x - y)
      (by rw [map_sub, hxy, sub_self])
    refine ⟨⟨A.strHom U f ^ k, k, rfl⟩, ?_⟩
    rw [map_pow] at hk
    exact sub_eq_zero.mp (by rw [← mul_sub]; exact hk)

/-! ### The bridge -/

/-- The quasi-coherent graded algebra given by the graded rings of sections of `A` over the affine
opens. -/
noncomputable def toGradedAlgebra : RelativeProj.GradedAlgebra S where
  ring U := CommRingCat.of (A.sectionRing U.toOpens)
  grading U := A.grading U.toOpens
  gradedRing U := A.instGradedRing U.toOpens
  str U := CommRingCat.ofHom (A.strHom U.toOpens)
  str_mem U r := A.strHom_mem U.toOpens r
  res h := A.res h
  res_id U := by
    refine GradedRingHom.ext fun x ↦ ?_
    change A.resRingHom (le_refl U.toOpens) x = x
    exact RingHom.congr_fun (A.resRingHom_id U.toOpens) x
  res_comp hUV hVW := by
    refine GradedRingHom.ext fun x ↦ ?_
    change A.resRingHom (hUV.trans hVW) x = A.resRingHom hUV (A.resRingHom hVW x)
    exact RingHom.congr_fun (A.resRingHom_comp hUV hVW) x
  res_str h r := A.resRingHom_strHom h r
  isLocalization U f := A.isLocalization_strHom U.2 f rfl (S.basicOpen_le f)

end SheafGradedAlgebra

end DCAG.AlgebraicGeometry.RelativeProjBridge

end
