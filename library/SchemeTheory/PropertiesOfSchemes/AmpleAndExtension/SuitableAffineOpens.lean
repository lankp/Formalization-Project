/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/AmpleAndExtension/SuitableAffineOpens.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# A separated dense open subscheme

## Main results

* `AlgebraicGeometry.exists_dense_open_isSeparated`: a quasi-compact scheme has a separated dense
  open subscheme.

## References

* [Stacks Project, Tag 03J1](https://stacks.math.columbia.edu/tag/03J1)
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A scheme with a separated morphism to a separated scheme is separated. -/
private theorem isSeparated_of_hom {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f]
    [Scheme.IsSeparated Y] : Scheme.IsSeparated X :=
  ⟨by rw [← terminal.comp_from f]; infer_instance⟩

/-- The coproduct of two separated schemes is separated. -/
private theorem isSeparated_coprod {X Y : Scheme.{u}} [Scheme.IsSeparated X]
    [Scheme.IsSeparated Y] : Scheme.IsSeparated (X ⨿ Y) := by
  let fX : X ⟶ (⊤_ Scheme.{u}) := terminal.from X
  let fY : Y ⟶ (⊤_ Scheme.{u}) := terminal.from Y
  let codiag : (⊤_ Scheme.{u}) ⨿ (⊤_ Scheme.{u}) ⟶ (⊤_ Scheme.{u}) :=
    coprod.desc (𝟙 _) (𝟙 _)
  have hcodiag : IsSeparated codiag := IsSeparated.of_isAffineHom codiag
  have hmap : IsSeparated (coprod.map fX fY) :=
    IsZariskiLocalAtTarget.coprodMap fX fY inferInstance inferInstance
  exact isSeparated_of_hom (coprod.map fX fY ≫ codiag)

/-- The union of two disjoint separated opens is separated. -/
private theorem isSeparated_open_sup_of_disjoint {X : Scheme.{u}} (U V : X.Opens)
    (hUV : Disjoint U V) (hU : Scheme.IsSeparated U) (hV : Scheme.IsSeparated V) :
    Scheme.IsSeparated ((U ⊔ V : X.Opens).toScheme) := by
  let S : X.Opens := U ⊔ V
  let f : U.toScheme ⟶ S.toScheme := X.homOfLE le_sup_left
  let g : V.toScheme ⟶ S.toScheme := X.homOfLE le_sup_right
  let : IsOpenImmersion f := inferInstance
  let : IsOpenImmersion g := inferInstance
  have hcompl : IsCompl f.opensRange g.opensRange := by
    rw [Scheme.opensRange_homOfLE, Scheme.opensRange_homOfLE, isCompl_iff]
    constructor
    · rw [disjoint_iff] at hUV
      rw [disjoint_iff, ← Scheme.Hom.preimage_inf, hUV, Scheme.Hom.preimage_bot]
    · rw [codisjoint_iff_le_sup, ← Scheme.Hom.preimage_sup]
      simp [S]
  obtain ⟨hc⟩ := nonempty_isColimit_binaryCofanMk_of_isCompl f g hcompl
  let e : U.toScheme ⨿ V.toScheme ≅ S.toScheme :=
    (coprodIsCoprod _ _).coconePointUniqueUpToIso hc
  let : Scheme.IsSeparated (U.toScheme ⨿ V.toScheme) := isSeparated_coprod
  exact isSeparated_of_hom e.inv

/-- An open contained in an affine open is separated. -/
private theorem isSeparated_of_affine_open_superset {X : Scheme.{u}}
    (U V : X.Opens) (hUV : U ≤ V) (hV : IsAffineOpen V) : Scheme.IsSeparated U := by
  let : IsAffine V.toScheme := hV
  let f : U.toScheme ⟶ V.toScheme := X.homOfLE hUV
  exact isSeparated_of_hom f

/-- A separated open `V'` and an affine open `A` give a separated open that contains `V'`, lies in
`V' ⊔ A` and whose closure contains `A`. -/
private theorem exists_separated_open_sup {X : Scheme.{u}} {V' A : X.Opens}
    (hV' : Scheme.IsSeparated V') (hA : IsAffineOpen A) :
    ∃ V : X.Opens, V' ≤ V ∧ V ≤ V' ⊔ A ∧ (A : Set X) ⊆ closure (V : Set X) ∧
      Scheme.IsSeparated V := by
  let W : X.Opens := A ⊓ ⟨(closure (V' : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  have hdisj : Disjoint V' W := disjoint_iff.mpr <| TopologicalSpace.Opens.ext <|
    Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ hx.2.2 (subset_closure hx.1)
  refine ⟨V' ⊔ W, le_sup_left, sup_le_sup_left inf_le_left V', fun x hx ↦ ?_,
    isSeparated_open_sup_of_disjoint V' W hdisj hV'
      (isSeparated_of_affine_open_superset W A inf_le_left hA)⟩
  by_cases h : x ∈ closure (V' : Set X)
  · exact closure_mono (fun _ hy ↦ Or.inl hy) h
  · exact subset_closure (Or.inr ⟨hx, h⟩)

/-- The union of finitely many affine opens has a separated dense open. -/
private theorem exists_separated_open_dense_in_iSup {X : Scheme.{u}} :
    ∀ n (U : Fin n → X.Opens), (∀ i, IsAffineOpen (U i)) →
      ∃ V : X.Opens, V ≤ ⨆ i, U i ∧
        ((⨆ i, U i : X.Opens) : Set X) ⊆ closure (V : Set X) ∧ Scheme.IsSeparated V := by
  intro n
  induction n with
  | zero =>
      intro U hU
      refine ⟨⊥, bot_le, by simp, ?_⟩
      let : IsAffine (⊥ : X.Opens).toScheme := isAffineOpen_bot X
      infer_instance
  | succ n ih =>
      intro U hU
      obtain ⟨V', hle, hdense, hsep⟩ := ih (fun i ↦ U i.castSucc) fun i ↦ hU i.castSucc
      obtain ⟨V, hV'V, hVle, hlast, hVsep⟩ := exists_separated_open_sup hsep (hU (Fin.last n))
      have hsplit : ⨆ i, U i = (⨆ i : Fin n, U i.castSucc) ⊔ U (Fin.last n) :=
        le_antisymm (iSup_le fun i ↦ Fin.lastCases le_sup_right
            (fun j ↦ le_sup_of_le_left (le_iSup (fun j : Fin n ↦ U j.castSucc) j)) i)
          (sup_le (iSup_le fun i ↦ le_iSup U i.castSucc) (le_iSup U (Fin.last n)))
      rw [hsplit]
      exact ⟨V, hVle.trans (sup_le_sup_right hle _),
        Set.union_subset (hdense.trans (closure_mono hV'V)) hlast, hVsep⟩

/-- A quasi-compact scheme has a separated dense open subscheme. -/
@[stacks 03J1, sga "3 VIB 5.8.3" "special case"]
theorem exists_dense_open_isSeparated (X : Scheme.{u}) [CompactSpace X] :
    ∃ V : X.Opens, Dense (V : Set X) ∧ Scheme.IsSeparated V := by
  let : ∀ i, IsAffine ((X.affineOpenCover.openCover).X i) :=
    fun i ↦ Scheme.isAffine_affineOpenCover X X.affineOpenCover i
  let 𝒰 := X.affineOpenCover.openCover.finiteSubcover
  let n := Fintype.card 𝒰.I₀
  let e : Fin n ≃ 𝒰.I₀ := (Fintype.equivFin 𝒰.I₀).symm
  let U : Fin n → X.Opens := fun i ↦ (𝒰.f (e i)).opensRange
  have hcover : (⨆ i : Fin n, U i) = ⊤ := by
    simpa [U] using (e.iSup_comp (g := fun j : 𝒰.I₀ ↦ (𝒰.f j).opensRange)).trans
      𝒰.iSup_opensRange
  obtain ⟨V, -, hVdense, hVsep⟩ := exists_separated_open_dense_in_iSup n U
    (fun i ↦ isAffineOpen_opensRange (𝒰.f (e i)))
  refine ⟨V, ?_, hVsep⟩
  intro x
  exact hVdense (by simp [hcover])

end AlgebraicGeometry
