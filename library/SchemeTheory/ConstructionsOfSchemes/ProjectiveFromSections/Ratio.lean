/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveFromSections/Ratio.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.NonvanishingSpelling.Trivialize
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Ratios of global sections of an invertible module

Let `X` be a scheme, `L` an invertible `𝒪_X`-module and `(sᵢ)` a family of global sections of `L`.
Where `sᵢ` does not vanish, every `sₖ` is a unique multiple of `sᵢ`; the factor is the ratio `sₖ /
sᵢ`. The ratios satisfy the cocycle identity, and the loci where the `sᵢ` do not vanish cover `X` if
the `sᵢ` generate `L`.

## Main definitions

* `div`: the ratio `t / s` of a section of `L` by a nonvanishing one.
* `nvOpen`: `X_s`, the nonvanishing open of a global section.
* `nvCover`: the `i`-th nonvanishing open of a family of global sections.
* `ratio`: the ratio `sₖ / sᵢ`, a section of `𝒪_X` over the nonvanishing open of `sᵢ`.
* `GeneratesStalks`: a family of global sections generates `L`: the germs of the `sᵢ` generate every
  stalk of `L`.

## Main results

* `ratio_smul`: on the locus where `sᵢ` does not vanish, `(sₖ / sᵢ) · sᵢ = sₖ`.
* `resO_ratio_smul`: on every open where `sᵢ` does not vanish, `(sₖ / sᵢ) · sᵢ = sₖ`.
* `ratio_self`: the ratio of `sᵢ` by itself is `1`.
* `ratio_cocycle`: the cocycle identity `sₖ / sᵢ = (sⱼ / sᵢ) · (sₖ / sⱼ)`, on every open where
  neither `sᵢ` nor `sⱼ` vanishes.
* `isOpenCover_nvCover_of_generatesStalks`: the loci where the members of a generating family do not
  vanish cover `X`.

## References

* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.ModuleStalk

universe u

namespace DCAG.ProjectiveFromSections

variable {X : Scheme.{u}} {L : X.Modules}

/-- Restriction of a section of an `𝒪_X`-module to a smaller open. -/
abbrev resM {W W' : X.Opens} (h : W' ≤ W) (u : Γ(L, W)) : Γ(L, W') :=
  L.presheaf.map (homOfLE h).op u

/-- Restriction of a section of the structure sheaf to a smaller open. -/
abbrev resO {W W' : X.Opens} (h : W' ≤ W) (a : Γ(X, W)) : Γ(X, W') :=
  X.presheaf.map (homOfLE h).op a

/-- Restriction of a global section of an `𝒪_X`-module. -/
abbrev resT (W : X.Opens) (s : Γ(L, ⊤)) : Γ(L, W) := resM (le_top : W ≤ ⊤) s

/-- Restriction of a scalar multiple is the multiple by the restricted scalar. -/
theorem resM_smul {W W' : X.Opens} (h : W' ≤ W) (a : Γ(X, W)) (u : Γ(L, W)) :
    resM h (a • u) = resO h a • resM h u :=
  L.val.map_smul (homOfLE h).op a u

/-- Restricting the restriction of a global section is its restriction to the smaller open. -/
theorem resM_resT {W W' : X.Opens} (h : W' ≤ W) (s : Γ(L, ⊤)) :
    resM h (resT W s) = resT W' s :=
  (PresheafOfModules.map_comp_apply L.val (homOfLE le_top).op (homOfLE h).op s).symm

/-! ### Division by a nonvanishing section -/

variable [DCAG.Ample.IsInvertibleModule X L]

/-- `X_s`, the nonvanishing open of a global section. -/
abbrev nvOpen (L : X.Modules) [DCAG.Ample.IsInvertibleModule X L] (s : Γ(L, ⊤)) : X.Opens :=
  DCAG.NonvanishingOpen.nonvanishingOpen X L s

/-- Multiplication by a section is injective on every open where the section does not vanish. -/
theorem smul_injective (s : Γ(L, ⊤)) {W : X.Opens} (hW : W ≤ nvOpen L s) :
    Function.Injective fun a : Γ(X, W) ↦ a • resT W s :=
  (DCAG.NonvanishingSpelling.bijective_smul X L s hW).injective

/-- Two functions whose products with a nonvanishing section agree are equal. -/
theorem eq_of_smul_eq_smul (s : Γ(L, ⊤)) {W : X.Opens} (hW : W ≤ nvOpen L s) {a b : Γ(X, W)}
    (h : a • resT W s = b • resT W s) : a = b :=
  smul_injective s hW h

/-- The ratio `t / s` of a section of `L` by a nonvanishing one. -/
def div (s : Γ(L, ⊤)) {W : X.Opens} (hW : W ≤ nvOpen L s) (t : Γ(L, W)) : Γ(X, W) :=
  (DCAG.NonvanishingSpelling.existsUnique_smul_eq X L s hW t).choose

/-- The ratio satisfies `(t / s) · s = t`. -/
@[simp] theorem div_smul (s : Γ(L, ⊤)) {W : X.Opens} (hW : W ≤ nvOpen L s) (t : Γ(L, W)) :
    div s hW t • resT W s = t :=
  (DCAG.NonvanishingSpelling.existsUnique_smul_eq X L s hW t).choose_spec.1

/-- The ratio `t / s` is the only function whose product with `s` is `t`. -/
theorem eq_div (s : Γ(L, ⊤)) {W : X.Opens} (hW : W ≤ nvOpen L s) {t : Γ(L, W)} {a : Γ(X, W)}
    (h : a • resT W s = t) : a = div s hW t :=
  (DCAG.NonvanishingSpelling.existsUnique_smul_eq X L s hW t).choose_spec.2 a h

/-! ### The ratios of a family of global sections -/

variable {ι : Type*}

/-- The `i`-th nonvanishing open of a family of global sections. -/
abbrev nvCover (s : ι → Γ(L, ⊤)) (i : ι) : X.Opens := nvOpen L (s i)

/-- The ratio `sₖ / sᵢ`, a section of `𝒪_X` over the nonvanishing open of `sᵢ`. -/
def ratio (s : ι → Γ(L, ⊤)) (i k : ι) : Γ(X, nvCover s i) :=
  div (s i) le_rfl (resT (nvCover s i) (s k))

/-- On the locus where `sᵢ` does not vanish, `(sₖ / sᵢ) · sᵢ = sₖ`. -/
theorem ratio_smul (s : ι → Γ(L, ⊤)) (i k : ι) :
    ratio s i k • resT (nvCover s i) (s i) = resT (nvCover s i) (s k) :=
  div_smul _ _ _

/-- On every open where `sᵢ` does not vanish, `(sₖ / sᵢ) · sᵢ = sₖ`. -/
theorem resO_ratio_smul (s : ι → Γ(L, ⊤)) {i : ι} {W : X.Opens} (hi : W ≤ nvCover s i) (k : ι) :
    resO hi (ratio s i k) • resT W (s i) = resT W (s k) := by
  have h := congrArg (resM hi) (ratio_smul s i k)
  rwa [resM_smul, resM_resT, resM_resT] at h

/-- The ratio of `sᵢ` by itself is `1`. -/
@[simp] theorem ratio_self (s : ι → Γ(L, ⊤)) (i : ι) : ratio s i i = 1 :=
  (eq_div (s i) le_rfl (one_smul _ _)).symm

/-- The cocycle identity `sₖ / sᵢ = (sⱼ / sᵢ) · (sₖ / sⱼ)`, on every open where neither `sᵢ` nor
`sⱼ` vanishes. -/
theorem ratio_cocycle (s : ι → Γ(L, ⊤)) {i j : ι} {W : X.Opens} (hi : W ≤ nvCover s i)
    (hj : W ≤ nvCover s j) (k : ι) :
    resO hi (ratio s i k) = resO hi (ratio s i j) * resO hj (ratio s j k) := by
  refine eq_of_smul_eq_smul (s i) hi ?_
  rw [resO_ratio_smul s hi k, mul_comm, mul_smul, resO_ratio_smul s hi j, resO_ratio_smul s hj k]

/-- On every open where neither `sᵢ` nor `sⱼ` vanishes, `(sⱼ / sᵢ) · (sᵢ / sⱼ) = 1`. -/
theorem resO_ratio_mul_resO_ratio (s : ι → Γ(L, ⊤)) {i j : ι} {W : X.Opens}
    (hi : W ≤ nvCover s i) (hj : W ≤ nvCover s j) :
    resO hi (ratio s i j) * resO hj (ratio s j i) = 1 := by
  rw [← ratio_cocycle s hi hj i, ratio_self]
  exact map_one (X.presheaf.map (homOfLE hi).op).hom

/-! ### Generation and the nonvanishing cover -/

/-- A family of global sections generates `L`: the germs of the `sᵢ` generate every stalk of `L`. -/
@[ega "0 5.1.1", sga "6 II 2.1.1" "special case"]
def GeneratesStalks (s : ι → Γ(L, ⊤)) : Prop :=
  ∀ (x : X) (w : TopCat.Presheaf.stalk (C := Ab.{u}) L.presheaf x),
    ∃ (t : Finset ι) (r : ι → X.presheaf.stalk x),
      w = ∑ i ∈ t, r i • (L.presheaf.Γgerm x).hom (s i)

/-- At every point some member of a generating family does not vanish. -/
theorem exists_mem_nvCover_of_generatesStalks (s : ι → Γ(L, ⊤)) (hs : GeneratesStalks s) (x : X) :
    ∃ i, x ∈ nvCover s i := by
  by_contra hx
  simp only [not_exists] at hx
  obtain ⟨w, hw⟩ := DCAG.SectionProduct.exists_notMem_maximalSmul L x
  obtain ⟨t, r, hwr⟩ := hs x w
  refine hw (hwr ▸ Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_)
  have hi := hx i
  rw [DCAG.NonvanishingOpen.mem_nonvanishingOpen, DCAG.Ample.mem_nonvanishingLocus_iff,
    not_not] at hi
  exact hi

/-- The loci where the members of a generating family do not vanish cover `X`. -/
theorem isOpenCover_nvCover_of_generatesStalks (s : ι → Γ(L, ⊤)) (hs : GeneratesStalks s) :
    IsOpenCover (nvCover s) := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨i, hi⟩ := exists_mem_nvCover_of_generatesStalks s hs x
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, hi⟩

end DCAG.ProjectiveFromSections

end
