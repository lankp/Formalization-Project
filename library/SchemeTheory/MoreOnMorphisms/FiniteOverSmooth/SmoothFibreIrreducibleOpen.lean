/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/FiniteOverSmooth/SmoothFibreIrreducibleOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.AlgebraicClosureTransport
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.NormalMorphismIrreducibleOpen
public import SchemeTheory.Varieties.Smooth.Regular

/-!
# A geometrically irreducible open in the fibre of a smooth morphism

Let `h : V ⟶ U` be smooth and quasi-compact and let `v` be a point of `V`. If the residue field
`κ(h v)` is algebraically closed in `κ(v)`, then the connected component of `v` in the fibre of `h`
through `v` is open and geometrically irreducible over `κ(h v)`.

## Main results

* `AlgebraicGeometry.exists_geometricallyIrreducible_open_fibre_of_isAlgClosedIn`

## References

* [Stacks Project, Lemma 33.7.14 (Tag 04KV)](https://stacks.math.columbia.edu/tag/04KV)
* [Stacks Project, Lemma 38.4.8 (Tag 05HE)](https://stacks.math.columbia.edu/tag/05HE)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A connected open of the fibre of `h` through `v` which contains `v` is geometrically connected
over `κ(h v)` if this field is algebraically closed in `κ(v)`. -/
private theorem geometricallyConnected_fibre_open_of_isAlgClosedIn {V U : Scheme.{u}} (h : V ⟶ U)
    (v : V)
    (hclosed :
      letI : Algebra (U.residueField (h v)) (V.residueField v) :=
        ((U.residueFieldCongr rfl).inv ≫ h.residueFieldMap v).hom.toAlgebra
      IsAlgClosedIn (U.residueField (h v)) (V.residueField v))
    (T : (h.fiber (h v)).Opens) [ConnectedSpace T.toScheme] (hv : h.asFiber v ∈ T) :
    GeometricallyConnected (T.ι ≫ h.fiberToSpecResidueField (h v)) := by
  let k : Type u := U.residueField (h v)
  let r := U.fromSpecResidueField (h v)
  let t : T.toScheme := ⟨h.asFiber v, hv⟩
  let g : T.toScheme ⟶ Spec (.of k) := T.ι ≫ h.fiberToSpecResidueField (h v)
  let m : T.toScheme ⟶ V := T.ι ≫ h.fiberι (h v)
  have hmt : m t = v := Scheme.Hom.fiberι_asFiber h v
  have hq : r (g t) = h v := Scheme.fromSpecResidueField_apply (h v) _
  have : (g t).asIdeal.IsPrime := (g t).isPrime
  have : IsIso (m.residueFieldMap t) := isIso_residueFieldMap_of_isPreimmersion m t
  let E : V.residueField v ≅ T.toScheme.residueField t :=
    (V.residueFieldCongr hmt).symm ≪≫ asIso (m.residueFieldMap t)
  let φ : CommRingCat.of k ⟶ T.toScheme.residueField t :=
    CommRingCat.ofHom (algebraMap k (g t).asIdeal.ResidueField) ≫
      (Scheme.Spec.residueFieldIso (.of k) (g t)).inv ≫ g.residueFieldMap t
  have hφ : ((U.residueFieldCongr rfl).inv ≫ h.residueFieldMap v) ≫ E.hom = φ := by
    have h₁ := residueFieldMap_square_of_eq h g m r
      (by simp only [m, g, r, Category.assoc, h.fiber_fac]) t v (h v) hmt hq rfl
    have h₂ := algebraMap_residueField_comp_specResidueFieldIso_inv U (h v) (g t) hq
    simp only [φ, E, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc]
    rw [h₁, ← Category.assoc, ← h₂, Category.assoc]
  let : Algebra k (V.residueField v) :=
    ((U.residueFieldCongr rfl).inv ≫ h.residueFieldMap v).hom.toAlgebra
  let : Algebra k (T.toScheme.residueField t) := φ.hom.toAlgebra
  exact geometricallyConnected_of_connectedSpace_of_algebraicClosure_eq_bot g t
    (IsAlgClosedIn.of_ringEquiv_square (.refl k) E.commRingCatIsoToRingEquiv
      (fun c ↦ congrArg (fun j ↦ j.hom c) hφ) hclosed)

/-- A smooth quasi-compact morphism whose residue field extension at a point `v` is relatively
algebraically closed has a geometrically irreducible open neighbourhood of `v` in the fibre of `h`
through `v`. -/
theorem exists_geometricallyIrreducible_open_fibre_of_isAlgClosedIn {V U : Scheme.{u}}
    (h : V ⟶ U) [Smooth h] [QuasiCompact h] (v : V)
    (hclosed :
      letI : Algebra (U.residueField (h v)) (V.residueField v) :=
        ((U.residueFieldCongr rfl).inv ≫ h.residueFieldMap v).hom.toAlgebra
      IsAlgClosedIn (U.residueField (h v)) (V.residueField v)) :
    ∃ T : (h.fiber (h v)).Opens, h.asFiber v ∈ T ∧
      GeometricallyIrreducible (T.ι ≫ h.fiberToSpecResidueField (h v)) := by
  have : Smooth (h.fiberToSpecResidueField (h v)) :=
    inferInstanceAs (Smooth (pullback.snd h (U.fromSpecResidueField (h v))))
  have : QuasiCompact (h.fiberToSpecResidueField (h v)) :=
    inferInstanceAs (QuasiCompact (pullback.snd h (U.fromSpecResidueField (h v))))
  have : IsLocallyNoetherian (h.fiber (h v)) :=
    LocallyOfFiniteType.isLocallyNoetherian (h.fiberToSpecResidueField (h v))
  have : CompactSpace (h.fiber (h v)) :=
    (quasiCompact_iff_compactSpace (h.fiberToSpecResidueField (h v))).mp inferInstance
  have : IsNoetherian (h.fiber (h v)) := ⟨⟩
  have : Finite (_root_.ConnectedComponents (h.fiber (h v))) :=
    NoetherianSpace.finite_connectedComponents _
  have hclopen : IsClopen (connectedComponent (h.asFiber v)) :=
    isClopen_connectedComponent_of_finite_connectedComponents _
  let T : (h.fiber (h v)).Opens := ⟨connectedComponent (h.asFiber v), hclopen.2⟩
  have : ConnectedSpace T.toScheme :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have : CompactSpace T.toScheme := isCompact_iff_compactSpace.mp hclopen.1.isCompact
  have : QuasiCompact (T.ι ≫ h.fiberToSpecResidueField (h v)) := quasiCompact_of_compactSpace _
  have : GeometricallyConnected (T.ι ≫ h.fiberToSpecResidueField (h v)) :=
    geometricallyConnected_fibre_open_of_isAlgClosedIn h v hclosed T mem_connectedComponent
  have : GeometricallyIntegral (T.ι ≫ h.fiberToSpecResidueField (h v)) :=
    geometricallyIntegral_of_geometricallyConnected_of_isNormal _ fun K _ q ↦
      isNormal_of_isRegular _ (isRegular_of_smooth_over_field (pullback.snd _ q))
  exact ⟨T, mem_connectedComponent, inferInstance⟩

end AlgebraicGeometry
