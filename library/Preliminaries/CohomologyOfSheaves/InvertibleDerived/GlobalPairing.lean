/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InvertibleDerivedGlobalPairing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Preliminaries.SheavesOfModules.FlatFinitePresentation
public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.AssocTot
public import Preliminaries.CohomologyOfSheaves.KFlat.OnARingedSpace
public import Preliminaries.DerivedCategories.MapBifunctorHomotopyEquiv
import Preliminaries.SheavesOfModules.AssociatedSheaf.FreeRetract

/-!
# Global sections of a tensor pairing of complexes of finite free summands

Let $(Y, \mathcal O_Y)$ be a ringed space, $R = \Gamma(Y, \mathcal O_Y)$, and let $E$, $F$ be
complexes of direct summands of finite free $\mathcal O_Y$-modules, $E$ bounded.  If $\mathrm{Tot}(E
\otimes F)$ is homotopy equivalent to $\mathcal O_Y[0]$, then $\mathrm{Tot}(\Gamma(Y, E) \otimes_R
\Gamma(Y, F))$ is homotopy equivalent to $R[0]$.

## Main definitions

* `DCAG.Cohomology.InvertibleDerived.gammaTensorHomotopyEquiv`: this homotopy equivalence.

## References

* [Stacks Project, Tag 0FPF](https://stacks.math.columbia.edu/tag/0FPF)
* [Stacks Project, Tag 0FPG](https://stacks.math.columbia.edu/tag/0FPG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open Opposite TopologicalSpace DCAG.SheafOfModules.DerivedMonoidal DCAG.AssociatedSheaf
open StrictlyPerfect

universe u

namespace DCAG.Cohomology.InvertibleDerived

variable (Y : RingedSpace.{u, u})

/-- The global sections of a direct summand of a finite free $\mathcal O_Y$-module are a finite
projective $R$-module. -/
theorem gamma_finite_projective (G : OXMod.{u, u} Y) (hG : IsDirectSummandOfFiniteFree G) :
    Module.Finite (GlobalRing Y) ((gammaF Y).obj G) ∧
      Module.Projective (GlobalRing Y) ((gammaF Y).obj G) := by
  obtain ⟨n, ⟨ρ⟩⟩ := (isDirectSummandOfFiniteFree_iff_retract G).mp hG
  have := isIso_unit_free Y (ULift.{u} (Fin n))
  let ρ' : Retract G ((assocF Y).obj ((ModuleCat.free (GlobalRing Y)).obj (ULift.{u} (Fin n)))) :=
    ρ.trans (Retract.ofIso (StrictlyPerfect.finiteFreeIsoFree Y n ≪≫
      freeIsoAssociatedSheaf Y (RingHom.id (GlobalRing Y)) (ULift.{u} (Fin n))))
  let σ : Retract ((gammaF Y).obj G)
      ((ModuleCat.free (GlobalRing Y)).obj (ULift.{u} (Fin n))) :=
    (ρ'.map (gammaF Y)).trans (Retract.ofIso
      (asIso ((assocAdj Y).unit.app
        ((ModuleCat.free (GlobalRing Y)).obj (ULift.{u} (Fin n))))).symm)
  have hσ : σ.r.hom.comp σ.i.hom = LinearMap.id :=
    congrArg ModuleCat.Hom.hom σ.retract
  have : Module.Finite (GlobalRing Y)
      ((ModuleCat.free (GlobalRing Y)).obj (ULift.{u} (Fin n))) :=
    inferInstanceAs (Module.Finite _ (ULift.{u} (Fin n) →₀ GlobalRing Y))
  have : Module.Projective (GlobalRing Y)
      ((ModuleCat.free (GlobalRing Y)).obj (ULift.{u} (Fin n))) :=
    inferInstanceAs (Module.Projective _ (ULift.{u} (Fin n) →₀ GlobalRing Y))
  exact ⟨Module.Finite.of_surjective σ.r.hom
      (Function.LeftInverse.surjective (LinearMap.congr_fun hσ)),
    Module.Projective.of_split σ.i.hom σ.r.hom hσ⟩

/-- A coproduct of finite modules, all but finitely many of them zero, is finite. -/
theorem finite_coproduct_of_isZero {R : Type u} [CommRing R] {ι : Type}
    (F : ι → ModuleCat.{u} R) [∀ j, Module.Finite R (F j)] [HasCoproduct F] (s : Finset ι)
    (hs : ∀ j, j ∉ s → IsZero (F j)) : Module.Finite R (∐ F : ModuleCat R) := by
  classical
  let G : s → ModuleCat.{u} R := fun j ↦ F j
  have : Module.Finite R (∐ G : ModuleCat R) :=
    Module.Finite.equiv (ModuleCat.coprodIsoDirectSum G).symm.toLinearEquiv
  let f : (∐ G : ModuleCat R) ⟶ ∐ F := Sigma.desc (fun j ↦ Sigma.ι F j)
  have : Epi f := ⟨fun g h heq ↦ Sigma.hom_ext _ _ fun j ↦ by
    by_cases hj : j ∈ s
    · simpa only [f, Category.assoc, Sigma.ι_comp_desc_assoc] using
        congrArg (fun k ↦ Sigma.ι G ⟨j, hj⟩ ≫ k) heq
    · exact (hs j hj).eq_of_src _ _⟩
  exact Module.Finite.of_surjective f.hom ((ModuleCat.epi_iff_surjective f).mp inferInstance)

/-- The total tensor product of two complexes of finite projective modules, the first of them
bounded, has finite projective terms. -/
theorem tensor_finite_projective {R : Type u} [CommRing R]
    (P Q : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    (hPz : ∀ i, (i < a ∨ b < i) → IsZero (P.X i))
    (hP : ∀ i, Module.Finite R (P.X i) ∧ Module.Projective R (P.X i))
    (hQ : ∀ i, Module.Finite R (Q.X i) ∧ Module.Projective R (Q.X i)) (i : ℤ) :
    Module.Finite R ((P ⊗ Q).X i) ∧ Module.Projective R ((P ⊗ Q).X i) := by
  classical
  let F : {pq : ℤ × ℤ // pq.1 + pq.2 = i} → ModuleCat.{u} R :=
    fun pq ↦ P.X pq.1.1 ⊗ Q.X pq.1.2
  have : ∀ j, Module.Finite R (F j) := fun j ↦ by
    have := (hP j.1.1).1
    have := (hQ j.1.2).1
    exact Module.Finite.tensorProduct R _ _
  have : ∀ j, Module.Projective R (F j) := fun j ↦ by
    have := (hP j.1.1).2
    have := (hQ j.1.2).2
    change Module.Projective R (TensorProduct R (P.X j.1.1) (Q.X j.1.2))
    infer_instance
  change Module.Finite R (∐ F : ModuleCat R) ∧ Module.Projective R (∐ F : ModuleCat R)
  refine ⟨?_, Module.Projective.of_equiv (ModuleCat.coprodIsoDirectSum F).symm.toLinearEquiv⟩
  let s : Finset {pq : ℤ × ℤ // pq.1 + pq.2 = i} :=
    (Finset.Icc a b).map
      ⟨fun p ↦ ⟨(p, i - p), by lia⟩, fun p q h ↦ congrArg (fun z ↦ z.1.1) h⟩
  refine finite_coproduct_of_isZero F s fun j hj ↦ ?_
  have hj' : ¬(a ≤ j.1.1 ∧ j.1.1 ≤ b) := fun h ↦ hj (Finset.mem_map.mpr
    ⟨j.1.1, Finset.mem_Icc.mpr h, Subtype.ext (Prod.ext rfl (show i - j.1.1 = j.1.2 by
      have := j.2; lia))⟩)
  exact (MonoidalCategory.tensorRight (Q.X j.1.2)).map_isZero (hPz j.1.1 (by lia))

/-- A complex $P$ of finite projective $R$-modules is isomorphic to $\Gamma(Y, \mathcal F(P))$. -/
def unitIsoComplex (P : CochainComplex (ModuleCat.{u} (GlobalRing Y)) ℤ)
    (hP : ∀ i, Module.Finite (GlobalRing Y) (P.X i) ∧ Module.Projective (GlobalRing Y) (P.X i)) :
    P ≅ ((gammaF Y).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((assocF Y).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦
      haveI := (hP i).1
      haveI := (hP i).2
      haveI := isIso_assocAdj_unit Y (P.X i)
      asIso ((assocAdj Y).unit.app (P.X i)))
    (fun i j _ ↦ ((assocAdj Y).unit.naturality (P.d i j)).symm)

/-- $\Gamma(Y, \mathcal O_Y) \cong R$ as $R$-modules. -/
def gammaUnitIso :
    (gammaF Y).obj (SheafOfModules.unit _) ≅ 𝟙_ (ModuleCat.{u} (GlobalRing Y)) :=
  (gammaF Y).mapIso (DCAG.AssociatedSheaf.associatedSheafUnitIso Y
      (RingHom.id (GlobalRing Y))).symm ≪≫
    (haveI := isIso_assocAdj_unit Y (ModuleCat.of (GlobalRing Y) (GlobalRing Y));
      asIso ((assocAdj Y).unit.app (ModuleCat.of (GlobalRing Y) (GlobalRing Y)))).symm

/-- Let $E$, $F$ be complexes of direct summands of finite free $\mathcal O_Y$-modules, $E$ bounded.
If $\mathrm{Tot}(E \otimes F)$ is homotopy equivalent to $\mathcal O_Y[0]$, then
$\mathrm{Tot}(\Gamma(Y, E) \otimes_R \Gamma(Y, F))$ is homotopy equivalent to $R[0]$. -/
def gammaTensorHomotopyEquiv
    (E F : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf)) ℤ)
    (hE : ∀ i, IsDirectSummandOfFiniteFree (E.X i)) (hF : ∀ i, IsDirectSummandOfFiniteFree (F.X i))
    (a b : ℤ) (hEz : ∀ i, (i < a ∨ b < i) → IsZero (E.X i))
    (h : HomotopyEquiv (HomologicalComplex.mapBifunctor E F
      (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf) (ComplexShape.up ℤ))
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (SheafOfModules.unit _))) :
    HomotopyEquiv (((gammaF Y).mapHomologicalComplex (ComplexShape.up ℤ)).obj E ⊗
        ((gammaF Y).mapHomologicalComplex (ComplexShape.up ℤ)).obj F)
      (𝟙_ (CochainComplex (ModuleCat.{u} (GlobalRing Y)) ℤ)) := by
  let P := ((gammaF Y).mapHomologicalComplex (ComplexShape.up ℤ)).obj E
  let P' := ((gammaF Y).mapHomologicalComplex (ComplexShape.up ℤ)).obj F
  have hP : ∀ i, Module.Finite (GlobalRing Y) (P.X i) ∧ Module.Projective (GlobalRing Y) (P.X i) :=
    fun i ↦ gamma_finite_projective Y (E.X i) (hE i)
  have hP' : ∀ i, Module.Finite (GlobalRing Y) (P'.X i) ∧
      Module.Projective (GlobalRing Y) (P'.X i) :=
    fun i ↦ gamma_finite_projective Y (F.X i) (hF i)
  have hPz : ∀ i, (i < a ∨ b < i) → IsZero (P.X i) := fun i hi ↦
    (gammaF Y).map_isZero (hEz i hi)
  let h1 := HomotopyEquiv.ofIso (unitIsoComplex Y (P ⊗ P')
    (tensor_finite_projective P P' a b hPz hP hP'))
  let h2 := HomotopyEquiv.ofIso (((gammaF Y).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
    (assocTotIso Y P P'))
  let h3 : HomotopyEquiv (HomologicalComplex.mapBifunctor
      (((assocR Y).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)
      (((assocR Y).mapHomologicalComplex (ComplexShape.up ℤ)).obj P')
      (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf) (ComplexShape.up ℤ))
      (HomologicalComplex.mapBifunctor E
      F (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)
      (ComplexShape.up ℤ)) :=
    HomologicalComplex.mapBifunctorHomotopyEquiv _ _
      (HomotopyEquiv.ofIso (assocGammaIso Y E hE)) (HomotopyEquiv.ofIso (assocGammaIso Y F hF))
  let h4 := (gammaF Y).mapHomotopyEquiv (h3.trans h)
  let h5 := HomotopyEquiv.ofIso (((HomologicalComplex.singleMapHomologicalComplex (gammaF Y)
    (ComplexShape.up ℤ) 0).app (SheafOfModules.unit _)) ≪≫
      (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).mapIso (gammaUnitIso Y))
  exact h1.trans (h2.trans (h4.trans h5))

end DCAG.Cohomology.InvertibleDerived

end
