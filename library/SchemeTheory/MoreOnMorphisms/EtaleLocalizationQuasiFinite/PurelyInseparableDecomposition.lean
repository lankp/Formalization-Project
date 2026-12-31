/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/EtaleLocalizationQuasiFinite/
PurelyInseparableDecomposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.EtaleLocalizationQuasiFinite.Decomposition
public import SchemeTheory.MoreOnMorphisms.QuasiFiniteEtaleLocalisation

/-!
# Splitting off isolated points of a fibre by an étale base change

Let `f : X ⟶ S` be separated and locally of finite type, and let `x₁, …, xₙ` be distinct isolated
points of the fibre over `s`. There is an étale neighbourhood `(U, u)` of `s` such that `X ×_S U` is
the disjoint union of open and closed subschemes `W` and `Vᵢⱼ` with the following properties: `Vᵢⱼ`
is finite over `U` with one point `vᵢⱼ` over `u`, this point lies over `xᵢ`, the extension
`κ(vᵢⱼ)/κ(u)` is purely inseparable, and no point of `W` over `u` lies over some `xᵢ`.

## Main results

* `AlgebraicGeometry.exists_etaleNeighborhood_purelyInseparable_decomposition`

## References

* [Stacks Project, Lemma 37.41.5 (Tag 02LO)](https://stacks.math.columbia.edu/tag/02LO)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

universe u

/-- Let `Q ≤ V` be opens of `Y` and let `v` be a point of `V` lying in `Q`. If the residue field
extension of `V ⟶ Z` at `v` is purely inseparable, so is that of `Q ⟶ Z`. -/
private theorem isPurelyInseparable_residueFieldMap_ι_comp_of_le {Y Z : Scheme.{u}} {Q V : Y.Opens}
    (hle : Q ≤ V) (g : Y ⟶ Z) {v : V} {w : Q.toScheme} (hw : Y.homOfLE hle w = v) {z : Z}
    (hz : (V.ι ≫ g) v = z)
    (h : ((Z.residueFieldCongr hz).inv ≫ (V.ι ≫ g).residueFieldMap v).hom.IsPurelyInseparable) :
    ∃ hz' : (Q.ι ≫ g) w = z,
      ((Z.residueFieldCongr hz').inv ≫ (Q.ι ≫ g).residueFieldMap w).hom.IsPurelyInseparable := by
  subst hw
  have hq : Y.homOfLE hle ≫ V.ι ≫ g = Q.ι ≫ g := Scheme.homOfLE_ι_assoc ..
  revert hz h
  rw [← hq]
  intro hz h
  refine ⟨hz, ?_⟩
  rw [Scheme.residueFieldMap_comp]
  refine (congrArg (fun φ : Z.residueField z ⟶ Q.toScheme.residueField w ↦
    φ.hom.IsPurelyInseparable) (Category.assoc _ _ _)).mp (h.comp ?_)
  have hbij := (ConcreteCategory.isIso_iff_bijective
    ((Y.homOfLE hle).residueFieldMap w)).1 inferInstance
  algebraize [((Y.homOfLE hle).residueFieldMap w).hom]
  exact (AlgEquiv.ofBijective (Algebra.ofId _ _) hbij).isPurelyInseparable

/-- Finitely many pairwise distinct isolated points of a fibre of a separated morphism locally of
finite type split into finite open-and-closed pieces after an étale base change. Each distinguished
piece has singleton fibre and purely inseparable residue-field extension, and the residual piece
contains none of the specified points. -/
@[stacks 02LO, ega "IV 18.12.1" "separated case", ega "IV 18.12.3" "partial"]
theorem exists_etaleNeighborhood_purelyInseparable_decomposition
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] [IsSeparated f]
    (n : ℕ) (s : S) (x : Fin n → f.fiber s) (hx : Function.Injective x)
    (hxi : ∀ i, IsIsolatedPoint (x i)) :
    ∃ (U : EtaleNeighborhood S s)
      (m : Fin n → ℕ)
      (D : Option (Σ i, Fin (m i)) → (pullback f U.toBase).Opens)
      (v : ∀ i j, D (some ⟨i, j⟩)),
      Set.PairwiseDisjoint Set.univ (fun k ↦ (D k).1) ∧
      (⋃ k, (D k).1) = Set.univ ∧
      (∀ k, IsClopen (D k).1) ∧
      (∀ i j,
        let V := D (some ⟨i, j⟩)
        let g := V.ι ≫ pullback.snd f U.toBase
        IsFinite g ∧
          g ⁻¹' {U.point} = {v i j} ∧
          (V.ι ≫ pullback.fst f U.toBase) (v i j) = f.fiberι s (x i) ∧
          ∃ hvu : g (v i j) = U.point,
            ((U.scheme.residueFieldCongr hvu).inv ≫
              g.residueFieldMap (v i j)).hom.IsPurelyInseparable) ∧
      (∀ w : D none,
        ((D none).ι ≫ pullback.snd f U.toBase) w = U.point →
          ∀ i, ((D none).ι ≫ pullback.fst f U.toBase) w ≠ f.fiberι s (x i)) := by
  obtain ⟨U, m, V, v, hdata, hdistinct, hexhaust⟩ :=
    exists_etale_finite_opens_of_isolated_fiber_points f n s (fun i ↦ f.fiberι s (x i))
      (fun i ↦ f.apply_fiberι s _) ((f.fiberι s).isEmbedding.injective.comp hx)
      fun i ↦ (DCAG.Flatness.isIsolatedPoint_asFiber_fiberι_iff f _).2 (hxi i)
  have hfinite (a : Σ i, Fin (m i)) : IsFinite ((V a.1 a.2).ι ≫ pullback.snd f U.toBase) :=
    (hdata a.1 a.2).1
  obtain ⟨Q, hQclosed, hQV, hQdisj, hQmem⟩ :=
    Opens.exists_pairwise_disjoint_isClosed_le (fun a : Σ i, Fin (m i) ↦ V a.1 a.2)
      fun a ↦ isClosed_of_isFinite_ι_comp (V a.1 a.2) (pullback.snd f U.toBase)
  have hvQ (a : Σ i, Fin (m i)) : (v a.1 a.2).1 ∈ Q a :=
    hQmem a _ (v a.1 a.2).2 fun b hb hmb ↦ hb <| hdistinct <| by
      have hz : (⟨(v a.1 a.2).1, hmb⟩ : V b.1 b.2) = v b.1 b.2 :=
        (Set.ext_iff.1 (hdata b.1 b.2).2.1 _).1 (hdata a.1 a.2).2.2.2.1
      exact (congrArg Subtype.val hz).symm
  have hQ : IsClopen (⋃ a, (Q a : Set ↑(pullback f U.toBase)))ᶜ :=
    (isClopen_iUnion_of_finite fun a ↦ ⟨hQclosed a, (Q a).2⟩).compl
  let D (k : Option (Σ i, Fin (m i))) : (pullback f U.toBase).Opens := k.elim ⟨_, hQ.isOpen⟩ Q
  have hD : (D none : Set ↑(pullback f U.toBase)) =
      (⋃ a, (D (some a) : Set ↑(pullback f U.toBase)))ᶜ := rfl
  refine ⟨U, m, D, fun i j ↦ ⟨(v i j).1, hvQ ⟨i, j⟩⟩,
    fun a _ b _ hab ↦ Set.pairwise_disjoint_of_none_eq_compl_iUnion (T := (D · |>.1)) hD hQdisj hab,
    Set.iUnion_eq_univ_of_none_eq_compl_iUnion hD, ?_, fun i j ↦ ?_, fun w hw i hwi ↦ ?_⟩
  · exact Option.rec hQ fun a ↦ ⟨hQclosed a, (Q a).2⟩
  · obtain ⟨hfin, hfib, hvx, hvu, -, hpure⟩ := hdata i j
    exact ⟨isFinite_ι_comp_of_le_of_isClosed (hQV ⟨i, j⟩) (hQclosed _) _,
      fiber_ι_comp_eq_singleton_of_le (hQV ⟨i, j⟩) _ _ hfib (hvQ ⟨i, j⟩), hvx,
      isPurelyInseparable_residueFieldMap_ι_comp_of_le (hQV ⟨i, j⟩) _
        (Subtype.ext (Scheme.homOfLE_apply (hQV ⟨i, j⟩) _)) hvu hpure⟩
  · obtain ⟨j, hj⟩ := hexhaust i w.1 hw hwi
    exact w.2 (Set.mem_iUnion.2 ⟨⟨i, j⟩, hj ▸ hvQ ⟨i, j⟩⟩)

end AlgebraicGeometry
