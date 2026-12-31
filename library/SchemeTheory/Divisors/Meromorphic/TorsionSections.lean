/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/Meromorphic/TorsionSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.Topology.Sheaves.Skyscraper
public import SchemeTheory.Divisors.TorsionSubsheaf.Basic
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization

/-!
# Torsion sections on an integral scheme

## Main results

* `AlgebraicGeometry.torsion_section_tfae`: a section of a quasi-coherent module over a nonempty
  open is torsion at one stalk if and only if it is at each stalk, if and only if its germ at the
  generic point is zero.

## References

* [Stacks Project, Tag 0AXR](https://stacks.math.columbia.edu/tag/0AXR)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open DCAG.AlgebraicGeometry.TorsionSubsheaf (IsTorsionElement)
open DCAG.ModuleStalkSpecialization

universe u

namespace AlgebraicGeometry

/-- On an integral scheme, a section of a quasi-coherent module whose germ at the generic point is
zero is torsion in every stalk. -/
private lemma isTorsionElement_germ_of_germ_genericPoint_eq_zero {X : Scheme.{u}} [IsIntegral X]
    (F : X.Modules) [F.IsQuasicoherent] {U : X.Opens} (s : Γ(F, U)) {x : X} (hx : x ∈ U)
    (h : F.presheaf.germ U (genericPoint X) ((genericPoint_specializes x).mem_open U.isOpen hx) s =
      0) :
    letI := stalkModule F x
    IsTorsionElement (R := X.presheaf.stalk x) (M := ↑(F.presheaf.stalk x))
      (F.presheaf.germ U x hx s) := by
  let := stalkModule F x
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hx
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  let sV : Γ(F, V) := F.presheaf.map (homOfLE hVU).op s
  obtain ⟨c, hc, hcs⟩ := exists_smul_eq_of_germ_eq F hV
    ((genericPoint_specializes x).mem_open V.isOpen hxV) sV 0
    ((F.presheaf.germ_res_apply (homOfLE hVU) _ _ s).trans (h.trans (map_zero _).symm))
  refine ⟨X.presheaf.germ V x hxV c, fun h0 ↦ hc ?_, ?_⟩
  · rw [germ_injective_of_isIntegral X x hxV (h0.trans (map_zero _).symm)]
    exact Ideal.zero_mem _
  · rw [← F.presheaf.germ_res_apply (homOfLE hVU) x hxV s]
    exact (germ_smul F hxV c sV).symm.trans
      ((congrArg (F.presheaf.germ V x hxV) (hcs.trans (smul_zero c))).trans (map_zero _))

/-- On an integral scheme, a section of a module that is torsion in one stalk has germ zero at the
generic point. -/
private lemma germ_genericPoint_eq_zero_of_isTorsionElement_germ {X : Scheme.{u}} [IsIntegral X]
    (F : X.Modules) {U : X.Opens} (s : Γ(F, U)) {x : X} (hx : x ∈ U)
    (h : letI := stalkModule F x
      IsTorsionElement (R := X.presheaf.stalk x) (M := ↑(F.presheaf.stalk x))
        (F.presheaf.germ U x hx s)) :
    F.presheaf.germ U (genericPoint X) ((genericPoint_specializes x).mem_open U.isOpen hx) s =
      0 := by
  let := stalkModule F x
  let : Module X.functionField (F.presheaf.stalk (genericPoint X)) := stalkModule F _
  obtain ⟨r, hr, hrs⟩ := h
  have hη := (stalkSpecializes_smul F (genericPoint_specializes x) r _).symm.trans
    ((congrArg (F.presheaf.stalkSpecializes (genericPoint_specializes x)) hrs).trans (map_zero _))
  rw [germ_stalkSpecializes_apply F hx] at hη
  refine (smul_eq_zero.mp hη).resolve_left fun h0 ↦ hr ?_
  exact IsFractionRing.injective (X.presheaf.stalk x) X.functionField (h0.trans (map_zero _).symm)

/-- The unit of the adjunction of stalk and skyscraper presheaf at `x` vanishes on a section over an
open containing `x` if and only if its germ at `x` vanishes. -/
private lemma skyscraperPresheafStalkAdjunction_unit_app_eq_zero_iff {X : TopCat.{u}} (x : X)
    [∀ V : Opens X, Decidable (x ∈ V)] (P : TopCat.Presheaf AddCommGrpCat.{u} X) {U : Opens X}
    (hx : x ∈ U) (s : P.obj (op U)) :
    ((skyscraperPresheafStalkAdjunction x).unit.app P).app (op U) s = 0 ↔ P.germ U x hx s = 0 := by
  let e : P.stalk x ⟶ (if x ∈ U then P.stalk x else ⊤_ AddCommGrpCat.{u}) :=
    eqToHom (ite_eq_left hx).symm
  have h : ((skyscraperPresheafStalkAdjunction x).unit.app P).app (op U) = P.germ U x hx ≫ e :=
    (StalkSkyscraperPresheafAdjunctionAuxs.toSkyscraperPresheaf_app x (𝟙 _) (op U)).trans
      ((dite_eq_left hx).trans (congrArg (P.germ U x hx ≫ ·) (Category.id_comp _)))
  rw [h]
  exact map_eq_zero_iff (ConcreteCategory.hom e) (ConcreteCategory.bijective_of_isIso e).injective

/-- A section of a quasi-coherent module on an integral scheme is torsion at some stalk if
and only if it is torsion at every stalk; equivalently, its germ at the generic point and
its image in the pushforward from the generic point vanish. -/
@[stacks 0AXR]
theorem torsion_section_tfae
    (X : Scheme.{u}) [IsIntegral X] (F : X.Modules) [F.IsQuasicoherent]
    (U : X.Opens) [Nonempty U] (s : Γ(F, U)) :
    let η := genericPoint X
    let hη : η ∈ U :=
      ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr
        (by simpa using (inferInstance : Nonempty U))
    letI : ∀ V : X.Opens, Decidable (η ∈ V) := fun V ↦ Classical.propDecidable _
    let isTorsionAt (x : X) (hx : x ∈ U) : Prop :=
      letI : Module (X.presheaf.stalk x) ↑(F.presheaf.stalk x) :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := X.presheaf) F.val x
      IsTorsionElement (R := X.presheaf.stalk x)
        (M := ↑(F.presheaf.stalk x)) (F.presheaf.germ U x hx s)
    List.TFAE [
      ∃ (x : X) (hx : x ∈ U), isTorsionAt x hx,
      ∀ (x : X) (hx : x ∈ U), isTorsionAt x hx,
      F.presheaf.germ U η hη s = 0,
      ((skyscraperPresheafStalkAdjunction (C := AddCommGrpCat.{u}) η).unit.app
        F.presheaf).app (op U) s = 0] := by
  intro η hη isTorsionAt
  let : ∀ V : X.Opens, Decidable (η ∈ V) := fun V ↦ Classical.propDecidable _
  tfae_have 1 → 3 := fun ⟨_, hx, ht⟩ ↦ germ_genericPoint_eq_zero_of_isTorsionElement_germ F s hx ht
  tfae_have 3 → 2 := fun h _ hx ↦ isTorsionElement_germ_of_germ_genericPoint_eq_zero F s hx h
  tfae_have 2 → 1 := fun h ↦ ‹Nonempty U›.elim fun ⟨x, hx⟩ ↦ ⟨x, hx, h x hx⟩
  tfae_have 3 ↔ 4 :=
    (skyscraperPresheafStalkAdjunction_unit_app_eq_zero_iff η F.presheaf hη s).symm
  tfae_finish

end AlgebraicGeometry
