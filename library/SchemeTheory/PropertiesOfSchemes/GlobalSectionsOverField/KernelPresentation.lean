/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GlobalSectionsOverField/KernelPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.GlobalSectionsOverField.Opens

/-!
# Global sections as a kernel

Let `X` be a scheme over a field `k`, `F` a module and `W i` an open cover. The sequence
`0 ⟶ Γ(X, F) ⟶ ∏ i, Γ(W i, F) ⟶ ∏ (i, j), Γ(W i ⊓ W j, F)` of `k`-vector spaces is exact.

## Main definitions

* `AlgebraicGeometry.sectionsRestrictPi` and `AlgebraicGeometry.sectionsOverlapDiff`: the two maps
* `AlgebraicGeometry.sectionsKerEquiv`: the global sections as the kernel of the second

## Main results

* `AlgebraicGeometry.exists_section_of_isCompatible`: sections of a module glue.
* `AlgebraicGeometry.bijective_sectionsRestrictKer`

## References

* [Stacks Project, Tag 01AX](https://stacks.math.columbia.edu/tag/01AX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.ExternalTensorPullback

universe u

namespace AlgebraicGeometry

/-- Sections of a module over the members of an open cover that agree on the intersections come from
a global section. -/
theorem exists_section_of_isCompatible {X : Scheme.{u}} (F : X.Modules) {ι : Type*}
    {W : ι → X.Opens} (hW : ⨆ i, W i = ⊤) (x : ∀ i, Γ(F, W i))
    (hx : ∀ i j, F.presheaf.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op (x i)
      = F.presheaf.map (homOfLE (inf_le_right : W i ⊓ W j ≤ W j)).op (x j)) :
    ∃ s : Γ(F, ⊤), ∀ i, F.presheaf.map (homOfLE (le_top : W i ≤ ⊤)).op s = x i := by
  let S : TopCat.Sheaf AddCommGrpCat X := ⟨F.presheaf, F.isSheaf⟩
  exact (S.existsUnique_gluing' W ⊤ (fun _ ↦ homOfLE le_top) (by rw [hW]) x hx).exists

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (F : X.Modules)
  {ι : Type*} (W : ι → X.Opens)

/-- The restrictions of a global section to the members of a cover. -/
def sectionsRestrictPi :
    ↑(sectionsOverField k f F ⊤) →ₗ[k] (∀ i, ↑(sectionsOverField k f F (W i))) :=
  LinearMap.pi fun i ↦ sectionsOverFieldRestrict k f F (le_top (a := W i))

/-- The component of `sectionsRestrictPi` at `i` is restriction to `W i`. -/
@[simp] theorem sectionsRestrictPi_apply (s : ↑(sectionsOverField k f F ⊤)) (i : ι) :
    sectionsRestrictPi k f F W s i
      = sectionsOverFieldRestrict k f F (le_top (a := W i)) s := rfl

/-- The differences on `W i ⊓ W j` of the members of a family of sections. -/
def sectionsOverlapDiff :
    (∀ i, ↑(sectionsOverField k f F (W i))) →ₗ[k]
      (∀ p : ι × ι, ↑(sectionsOverField k f F (W p.1 ⊓ W p.2))) :=
  LinearMap.pi fun p ↦
    (sectionsOverFieldRestrict k f F (inf_le_left : W p.1 ⊓ W p.2 ≤ W p.1)).comp
        (LinearMap.proj p.1) -
      (sectionsOverFieldRestrict k f F (inf_le_right : W p.1 ⊓ W p.2 ≤ W p.2)).comp
        (LinearMap.proj p.2)

/-- The component of `sectionsOverlapDiff` at `(i, j)` is the difference of the restrictions to
`W i ⊓ W j`. -/
@[simp] theorem sectionsOverlapDiff_apply (x : ∀ i, ↑(sectionsOverField k f F (W i)))
    (p : ι × ι) :
    sectionsOverlapDiff k f F W x p
      = sectionsOverFieldRestrict k f F (inf_le_left : W p.1 ⊓ W p.2 ≤ W p.1) (x p.1) -
        sectionsOverFieldRestrict k f F (inf_le_right : W p.1 ⊓ W p.2 ≤ W p.2) (x p.2) := rfl

/-- The restrictions of a global section agree on the intersections. -/
theorem sectionsOverlapDiff_sectionsRestrictPi (s : ↑(sectionsOverField k f F ⊤)) :
    sectionsOverlapDiff k f F W (sectionsRestrictPi k f F W s) = 0 := by
  funext p
  refine sub_eq_zero.mpr ?_
  have key : ∀ {U V : X.Opens} (h : V ≤ U),
      sectionsOverFieldRestrict k f F h (sectionsOverFieldRestrict k f F (le_top (a := U)) s)
        = sectionsOverFieldRestrict k f F (le_top (a := V)) s := fun h ↦
    presheaf_map_map F (homOfLE le_top) (homOfLE h) (homOfLE le_top) s
  exact (key _).trans (key _).symm

/-- The restrictions of a global section, as a map to the kernel of `sectionsOverlapDiff`. -/
def sectionsRestrictKer : ↑(sectionsOverField k f F ⊤) →ₗ[k]
    LinearMap.ker (sectionsOverlapDiff k f F W) :=
  LinearMap.codRestrict _ (sectionsRestrictPi k f F W)
    (sectionsOverlapDiff_sectionsRestrictPi k f F W)

/-- The family underlying `sectionsRestrictKer` is `sectionsRestrictPi`. -/
@[simp] theorem sectionsRestrictKer_coe (s : ↑(sectionsOverField k f F ⊤)) :
    ((sectionsRestrictKer k f F W s : ∀ i, ↑(sectionsOverField k f F (W i))))
      = sectionsRestrictPi k f F W s := rfl

/-- For a cover, the global sections are the kernel of `sectionsOverlapDiff`. -/
theorem bijective_sectionsRestrictKer (hW : ⨆ i, W i = ⊤) :
    Function.Bijective (sectionsRestrictKer k f F W) := by
  refine ⟨fun s s' hss ↦ ?_, fun v ↦ ?_⟩
  · rw [← sub_eq_zero]
    refine eq_zero_of_sectionsOverFieldRestrict_eq_zero k f F hW (s - s') fun i ↦ ?_
    rw [map_sub, sub_eq_zero]
    exact congrFun (congrArg Subtype.val hss) i
  · obtain ⟨s, hs⟩ := exists_section_of_isCompatible F hW (fun i ↦ v.1 i) fun i j ↦
      sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp v.2) (i, j))
    exact ⟨s, Subtype.ext (funext fun i ↦ hs i)⟩

/-- For a cover, the `k`-linear equivalence of the global sections with the kernel of
`sectionsOverlapDiff`. -/
def sectionsKerEquiv (hW : ⨆ i, W i = ⊤) :
    ↑(sectionsOverField k f F ⊤) ≃ₗ[k] LinearMap.ker (sectionsOverlapDiff k f F W) :=
  LinearEquiv.ofBijective _ (bijective_sectionsRestrictKer k f F W hW)

/-- The section given by a family in the kernel restricts to the members of the family. -/
theorem sectionsKerEquiv_symm_apply_coe (hW : ⨆ i, W i = ⊤)
    (v : LinearMap.ker (sectionsOverlapDiff k f F W)) (i : ι) :
    sectionsOverFieldRestrict k f F (le_top (a := W i))
        ((sectionsKerEquiv k f F W hW).symm v) = v.1 i :=
  congrFun (congrArg Subtype.val ((sectionsKerEquiv k f F W hW).apply_symm_apply v)) i

end AlgebraicGeometry
