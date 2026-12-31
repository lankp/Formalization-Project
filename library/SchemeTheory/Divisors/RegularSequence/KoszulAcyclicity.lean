/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularSequence/KoszulAcyclicity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.KoszulStalkComplexIso
public import Preliminaries.SheavesOfModules.Exactness
public import SchemeTheory.Divisors.RegularSequence.KoszulAugmentation

/-!
# The Koszul complex of a regular sequence of sections

Let `f₁, …, f_r` be global sections of a sheaf of rings `O` on a space. The stalk at `x` of their
Koszul complex is the Koszul complex of the germs at `x`. Hence the Koszul complex is a resolution
of `O ⧸ (f₁, …, f_r)` if the germs form a Koszul-regular sequence at every point.

## Main results

* `DCAG.RegularSequence.exactAt_iff_forall_stalkAbFunctor_exactAt`: exactness is checked on stalks.
* `DCAG.RegularSequence.KoszulChainData.exactAt_chain_natCast_iff`
* `DCAG.RegularSequence.KoszulChainData.quasiIso_augmentation_of_forall_germ_isKoszulRegular`

## References

* [Stacks Project, Tag 01AG](https://stacks.math.columbia.edu/tag/01AG)
* [Stacks Project, Tag 062E](https://stacks.math.columbia.edu/tag/062E)
* [Stacks Project, Tag 062K](https://stacks.math.columbia.edu/tag/062K)
* [Stacks Project, Tag 063C](https://stacks.math.columbia.edu/tag/063C)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace

universe u

namespace DCAG.RegularSequence

variable {X : TopCat.{u}} {Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}}

/-- A complex of sheaves of modules is exact in a degree if and only if its complexes of stalks are.
-/
theorem exactAt_iff_forall_stalkAbFunctor_exactAt {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex
      (SheafOfModules.{u} (toRingCat (Opens.grothendieckTopology ↥X) Osharp)) c) (i : ι) :
    K.ExactAt i ↔ ∀ x : ↥X,
      (((stalkAbFunctor Osharp x).mapHomologicalComplex c).obj K).ExactAt i := by
  rw [HomologicalComplex.exactAt_iff,
    AlgebraicGeometry.SheafOfModules.exact_iff_stalkShortComplex_exact]
  exact Iff.rfl

variable {r : ℕ}
  {A : SheafOfModules.TensorExteriorSymmetricAlgebras (Opens.grothendieckTopology ↥X)
    (koszulFreeSheaf Osharp r)}
  {φ : koszulFreeSheaf Osharp r ⟶
    SheafOfModules.unit (toRingCat (Opens.grothendieckTopology ↥X) Osharp)}

namespace KoszulChainData

variable (K : KoszulChainData.{u, u, u} A φ)
  (f : Fin r → ↑(Osharp.obj.obj (op (⊤ : Opens ↥X))))
  (hφ : ∀ k : Fin r,
    ((SheafOfModules.unit (toRingCat (Opens.grothendieckTopology ↥X) Osharp)).freeHomEquiv φ
      (ULift.up k)).val (op (⊤ : Opens ↥X)) = f k)

include hφ in
/-- The Koszul complex of sheaves is exact in degree `n` if and only if the Koszul complexes of the
germs are. -/
theorem exactAt_chain_natCast_iff (n : ℕ) :
    K.chain.ExactAt (n : ℤ) ↔ ∀ x : ↥X,
      (Koszul.seqComplex fun k ↦
        TopCat.Presheaf.germ Osharp.obj (⊤ : Opens ↥X) x (Opens.mem_top x) (f k)).ExactAt n := by
  rw [exactAt_iff_forall_stalkAbFunctor_exactAt]
  refine forall_congr' fun x ↦ ?_
  rw [ChainComplexIntBridge.exactAt_iff_of_iso (K.stalkChainIso f hφ x) (n : ℤ)]
  exact ChainComplexIntBridge.natToIntAb_exactAt_iff _ n

include hφ in
/-- The homology of the Koszul complex of sheaves vanishes in degree `n` if and only if that of the
Koszul complexes of the germs does. -/
theorem isZero_homology_chain_natCast_iff (n : ℕ) :
    IsZero (K.chain.homology (n : ℤ)) ↔ ∀ x : ↥X,
      IsZero ((Koszul.seqComplex fun k ↦
        TopCat.Presheaf.germ Osharp.obj (⊤ : Opens ↥X) x (Opens.mem_top x) (f k)).homology n) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology, K.exactAt_chain_natCast_iff f hφ n]
  exact forall_congr' fun _ ↦ HomologicalComplex.exactAt_iff_isZero_homology _ _

/-- The homology of the Koszul complex vanishes in negative degrees. -/
theorem isZero_homology_chain_of_neg (n : ℤ) (hn : n < 0) : IsZero (K.chain.homology n) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (K.isZero_chain_X_of_neg hn)

include hφ in
/-- If the germs form a Koszul-regular sequence at every point, then the homology of the Koszul
complex vanishes in nonzero degrees. -/
theorem isZero_homology_chain_of_forall_germ_isKoszulRegular
    (h : ∀ x : ↥X, Koszul.IsKoszulRegular fun k ↦
      TopCat.Presheaf.germ Osharp.obj (⊤ : Opens ↥X) x (Opens.mem_top x) (f k))
    (n : ℤ) (hn : n ≠ 0) : IsZero (K.chain.homology n) := by
  rcases lt_trichotomy n 0 with hneg | rfl | hpos
  · exact K.isZero_homology_chain_of_neg n hneg
  · exact absurd rfl hn
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hpos.le
    exact (K.isZero_homology_chain_natCast_iff f hφ m).2 fun x ↦ h x m (by lia)

include hφ in
/-- If the germs form a Koszul-regular sequence at every point, then the augmentation of the Koszul
complex is a quasi-isomorphism. -/
theorem quasiIso_augmentation_of_forall_germ_isKoszulRegular
    (h : ∀ x : ↥X, Koszul.IsKoszulRegular fun k ↦
      TopCat.Presheaf.germ Osharp.obj (⊤ : Opens ↥X) x (Opens.mem_top x) (f k)) :
    QuasiIso K.augmentation :=
  K.quasiIso_augmentation (K.isZero_homology_chain_of_forall_germ_isKoszulRegular f hφ h)

end KoszulChainData

/-- The statement of `quasiIso_augmentation_of_forall_germ_isKoszulRegular` for `koszulAugmentation
φ`. -/
theorem quasiIso_koszulAugmentation_of_forall_germ_isKoszulRegular
    (φ : koszulFreeSheaf Osharp r ⟶
      SheafOfModules.unit (toRingCat (Opens.grothendieckTopology ↥X) Osharp))
    (f : Fin r → ↑(Osharp.obj.obj (op (⊤ : Opens ↥X))))
    (hφ : ∀ k : Fin r,
      ((SheafOfModules.unit (toRingCat (Opens.grothendieckTopology ↥X) Osharp)).freeHomEquiv φ
        (ULift.up k)).val (op (⊤ : Opens ↥X)) = f k)
    (h : ∀ x : ↥X, Koszul.IsKoszulRegular fun k ↦
      TopCat.Presheaf.germ Osharp.obj (⊤ : Opens ↥X) x (Opens.mem_top x) (f k)) :
    QuasiIso (koszulAugmentation φ) :=
  (koszulChainData φ).quasiIso_augmentation_of_forall_germ_isKoszulRegular f hφ h

end DCAG.RegularSequence

end
