/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SubmoduleAgree/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.SubmoduleGlueLocality.Basic
public import SchemeTheory.PropertiesOfSchemes.SubmodulePrimitives.CoRestrict

/-!
# Agreement of submodules over the opens inside an intersection

Let `F` be a module on a scheme `X`.

## Main definitions

* `DCAG.AlgebraicGeometry.SubmoduleAgree.pairOpens`,
  `DCAG.AlgebraicGeometry.SubmoduleAgree.pairPieces`: the families given by two opens and by two
  submodules.

## Main results

* `DCAG.AlgebraicGeometry.SubmoduleAgree.obj_eq_of_restrictTo_eq`: submodules with the same
  restriction to `W` have the same sections over the opens inside `W`.
* `DCAG.AlgebraicGeometry.SubmoduleAgree.coRestrict_restrictTo_obj_of_le`: over an open inside the
  range of `f`, the submodule `coRestrict f (restrictTo f M)` has the sections of `M`.
* `DCAG.AlgebraicGeometry.SubmoduleAgree.agree_pair`: two submodules with the same sections over the
  opens inside `U ⊓ V` satisfy the condition for glueing.

## References

* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.SubmoduleAgree

open DCAG.AlgebraicGeometry.SubmoduleGlueOpens DCAG.AlgebraicGeometry.SubmoduleRestrict
open DCAG.AlgebraicGeometry.SubmodulePrimitives

variable {Y X : Scheme.{u}} {F : X.Modules}

/-- If `Z` lies in the range of the open immersion `f`, then `f ''ᵁ (f ⁻¹ᵁ Z)` contains `Z`. -/
private theorem mem_image_preimage_of_le_opensRange (f : Y ⟶ X) [IsOpenImmersion f]
    {Z : X.Opens} (hZ : Z ≤ f.opensRange) {x : X} (hx : x ∈ Z) : x ∈ f ''ᵁ (f ⁻¹ᵁ Z) :=
  (Scheme.Hom.image_preimage_eq_opensRange_inf f Z).symm ▸ (⟨hZ hx, hx⟩ : x ∈ f.opensRange ⊓ Z)

/-- Let `Z` lie in the range of `f`. A section over `Z` lies in `M` if its restriction to
`f ''ᵁ (f ⁻¹ᵁ Z)` does. -/
private theorem mem_of_restrict_image_preimage_mem (f : Y ⟶ X) [IsOpenImmersion f]
    (M : F.Submodule) {Z : X.Opens} (hZ : Z ≤ f.opensRange) {s : Γ(F, Z)}
    (hs : F.presheaf.map (homOfLE (f.image_preimage_le Z)).op s ∈ M.obj (op (f ''ᵁ (f ⁻¹ᵁ Z)))) :
    s ∈ M.obj (op Z) :=
  M.isSheaf s fun _ hx ↦ ⟨_, homOfLE (f.image_preimage_le Z), hs,
    mem_image_preimage_of_le_opensRange f hZ hx⟩

/-- Two submodules with the same restriction to `W` have the same sections over every open inside
`W`. -/
theorem obj_eq_of_restrictTo_eq {W : X.Opens} {N M : F.Submodule}
    (h : restrictTo W.ι N = restrictTo W.ι M) {Z : X.Opens} (hZ : Z ≤ W) :
    N.obj (op Z) = M.obj (op Z) := by
  have key : ∀ x : Γ(F, W.ι ''ᵁ (W.ι ⁻¹ᵁ Z)),
      (x ∈ N.obj (op (W.ι ''ᵁ (W.ι ⁻¹ᵁ Z)))) = (x ∈ M.obj (op (W.ι ''ᵁ (W.ι ⁻¹ᵁ Z)))) :=
    fun x ↦ congrArg (fun Q : (F.restrict W.ι).Submodule ↦ x ∈ Q.obj (op (W.ι ⁻¹ᵁ Z))) h
  have hW : Z ≤ W.ι.opensRange := by rw [W.opensRange_ι]; exact hZ
  exact SetLike.ext fun s ↦ ⟨fun hs ↦ mem_of_restrict_image_preimage_mem W.ι M hW
      (Eq.mp (key _) (N.map_mem (homOfLE (W.ι.image_preimage_le Z)).op hs)),
    fun hs ↦ mem_of_restrict_image_preimage_mem W.ι N hW
      (Eq.mpr (key _) (M.map_mem (homOfLE (W.ι.image_preimage_le Z)).op hs))⟩

/-- Over an open inside the range of `f`, the submodule `coRestrict f (restrictTo f M)` has the
sections of `M`. -/
theorem coRestrict_restrictTo_obj_of_le (f : Y ⟶ X) [IsOpenImmersion f] (M : F.Submodule)
    {V : X.Opens} (hV : V ≤ f.opensRange) :
    (coRestrict f (restrictTo f M)).obj (op V) = M.obj (op V) := by
  refine SetLike.ext fun s ↦ ⟨fun hs ↦ ?_, fun hs V' h ↦ ?_⟩
  · exact mem_of_restrict_image_preimage_mem f M hV (hs (f ⁻¹ᵁ V) (f.image_preimage_le V))
  · exact M.map_mem (homOfLE h).op hs

/-- Over an open inside `W`, the submodule `coRestrict W.ι (restrictTo W.ι M)` has the sections of
`M`. -/
theorem coRestrict_restrictTo_obj_of_le_opens (W : X.Opens) (M : F.Submodule) {V : X.Opens}
    (hVW : V ≤ W) :
    (coRestrict W.ι (restrictTo W.ι M)).obj (op V) = M.obj (op V) :=
  coRestrict_restrictTo_obj_of_le W.ι M (by rw [W.opensRange_ι]; exact hVW)

/-- The family of the two opens `U` and `V`. Its index type lies in the universe of the scheme, as
the lemmas on covers require. -/
def pairOpens (U V : X.Opens) : ULift.{u} Bool → X.Opens :=
  fun b ↦ bif b.down then V else U

/-- The family of the two submodules `N₀` and `N₁`, with the index type of `pairOpens`. -/
def pairPieces (N₀ N₁ : F.Submodule) : ULift.{u} Bool → F.Submodule :=
  fun b ↦ bif b.down then N₁ else N₀

/-- The member of `pairOpens U V` at `false` is `U`. -/
@[simp] theorem pairOpens_up_false (U V : X.Opens) :
    pairOpens U V (ULift.up false) = U := rfl

/-- The member of `pairOpens U V` at `true` is `V`. -/
@[simp] theorem pairOpens_up_true (U V : X.Opens) :
    pairOpens U V (ULift.up true) = V := rfl

/-- The member of `pairPieces N₀ N₁` at `false` is `N₀`. -/
@[simp] theorem pairPieces_up_false (N₀ N₁ : F.Submodule) :
    pairPieces N₀ N₁ (ULift.up false) = N₀ := rfl

/-- The member of `pairPieces N₀ N₁` at `true` is `N₁`. -/
@[simp] theorem pairPieces_up_true (N₀ N₁ : F.Submodule) :
    pairPieces N₀ N₁ (ULift.up true) = N₁ := rfl

/-- Two submodules with the same sections over the opens inside `U` and `V` agree as a family over
`U` and `V`. -/
theorem agree_pair {U V : X.Opens} {N₀ N₁ : F.Submodule}
    (h : ∀ Z : X.Opens, Z ≤ U → Z ≤ V → N₀.obj (op Z) = N₁.obj (op Z)) :
    Agree (pairOpens.{u} U V) (pairPieces.{u} N₀ N₁) := by
  rintro ⟨i⟩ ⟨j⟩ Z hi hj
  cases i <;> cases j
  · rfl
  · exact h Z hi hj
  · exact (h Z hj hi).symm
  · rfl

/-- The union of the family `pairOpens U V` is `U ⊔ V`. -/
theorem iSup_pairOpens (U V : X.Opens) : ⨆ b, pairOpens.{u} U V b = U ⊔ V := by
  refine le_antisymm (iSup_le ?_) (sup_le ?_ ?_)
  · rintro ⟨b⟩; cases b
    · exact le_sup_left
    · exact le_sup_right
  · exact le_iSup_of_le (ULift.up false) le_rfl
  · exact le_iSup_of_le (ULift.up true) le_rfl

end DCAG.AlgebraicGeometry.SubmoduleAgree
