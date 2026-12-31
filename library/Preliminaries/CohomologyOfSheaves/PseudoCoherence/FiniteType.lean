/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/FiniteTypeDegreeZero.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/ImmersionIndependence.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/StructureSheafDegreeZero.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/PushforwardPseudoCoherent.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/CyclesLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Defs
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Preliminaries.Categories.Functor.NatIsoMonoEpi
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.BoundedComplexes
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.LocalApproximation
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
import Preliminaries.Tags.StacksAttribute

/-!
# Pseudo-coherence and modules of finite type

Let `X` be a ringed space. An `O_X`-module is of finite type exactly when it is locally a quotient
of a finite free module. If an object of the derived category is `m`-pseudo-coherent and has no
cohomology in degrees above `m`, then its cohomology in degree `m` is of finite type; conversely, an
object without cohomology in degrees above `m`, whose cohomology in degree `m` is of finite type, is
`m`-pseudo-coherent.

## Main results

* `AlgebraicGeometry.RingedSpace.isFiniteType_of_exists_local_epi` and
  `AlgebraicGeometry.RingedSpace.exists_epi_finiteFree_of_isFiniteType`: modules of finite type as
  local quotients of finite free modules.
* `AlgebraicGeometry.RingedSpace.isFiniteType_homology_of_isPseudoCoherentFrom` and
  `AlgebraicGeometry.RingedSpace.isPseudoCoherentComplexFrom_of_isFiniteType_homology`: the
  relation with pseudo-coherence.

## References

* [Stacks Project, Tag 08DN](https://stacks.math.columbia.edu/tag/08DN)
* [Stacks Project, Tag 09V9](https://stacks.math.columbia.edu/tag/09V9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

universe d u v₁ u₁

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [∀ Y, HasWeakSheafify (J.over Y) AddCommGrpCat.{u}]
  [∀ Y, (J.over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- A sheaf of modules isomorphic to one of finite type is of finite type. -/
theorem IsFiniteType.of_iso {M N : SheafOfModules.{u} R} (h : M.IsFiniteType) (e : M ≅ N) :
    N.IsFiniteType := by
  obtain ⟨σ, hσ⟩ := h.exists_localGeneratorsData
  have (i : σ.I) : IsIso ((overFunctor R (σ.X i)).map e.hom) := inferInstance
  exact ⟨⟨σ.I, σ.X, σ.coversTop, fun i ↦
      (σ.generators i).ofEpi ((overFunctor R (σ.X i)).map e.hom)⟩,
    ⟨fun i ↦ ⟨(hσ.isFiniteType i).finite⟩⟩⟩

end SheafOfModules

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u, u}}

/-- An `O_X`-module `M` is of finite type if every point has an open neighbourhood `W` with an
epimorphism to `M|_W` from a direct summand of a finite free `O_W`-module. -/
theorem isFiniteType_of_exists_local_epi (M : OXMod.{u, u} X)
    (h : ∀ x : X.carrier, ∃ W : Opens X.carrier, x ∈ W ∧
      ∃ A : OXMod.{u, u} (X.restrict W.isOpenEmbedding), IsDirectSummandOfFiniteFree A ∧
        ∃ q : A ⟶ (restrictModules X W).obj M, Epi q) :
    SheafOfModules.IsFiniteType (R := structureSheafOfRings X) M := by
  have key (x : X.carrier) : ∃ W : Opens X.carrier, x ∈ W ∧
      ∃ G : (M.over W).GeneratingSections, G.IsFiniteType := by
    obtain ⟨W, hxW, A, hA, q, hq⟩ := h x
    obtain ⟨n, ⟨ρ⟩⟩ := (isDirectSummandOfFiniteFree_iff_retract _).1 hA
    let G := (SheafOfModules.free.generatingSections
      (R := structureSheafOfRings (X.restrict W.isOpenEmbedding)) (ULift.{u} (Fin n))).ofEpi
        ((finiteFreeIsoFree _ n).inv ≫ ρ.r ≫ q)
    let E := sheafOfModulesEquivRestrict X W
    let η : SheafOfModules.unit ((structureSheafOfRings X).over W) ≅ E.inverse.obj
        (SheafOfModules.unit (structureSheafOfRings (X.restrict W.isOpenEmbedding))) :=
      (W.sheafOfModulesEquivOverInverseUnit (structureSheafOfRings X)).symm
    let e : E.inverse.obj ((restrictModules X W).obj M) ⟶ M.over W :=
      (E.unitIso.app (M.over W)).inv
    have : Epi e := IsIso.epi_of_iso (E.unitIso.app (M.over W)).inv
    let G' := (G.map E.inverse η).ofEpi e
    exact ⟨W, hxW, G', ⟨inferInstanceAs (Finite (ULift.{u} (Fin n)))⟩⟩
  choose W hxW G hG using key
  let σ : SheafOfModules.LocalGeneratorsData.{u} M :=
    { I := (X.carrier : Type u)
      X := W
      coversTop := (Opens.coversTop_iff (X.carrier : Type u) W).mpr (IsOpenCover.mk (Opens.ext
        (Set.eq_univ_of_forall fun x ↦ (Opens.mem_iSup (s := W)).2 ⟨x, hxW x⟩)))
      generators := G }
  constructor
  exact ⟨σ, SheafOfModules.LocalGeneratorsData.IsFiniteType.mk (p := σ) hG⟩

/-- If an `O_X`-module `F` is of finite type, then every point has an open neighbourhood `W` with an
epimorphism `O_W^{⊕ n} ⟶ F|_W`. -/
theorem exists_epi_finiteFree_of_isFiniteType (F : OXMod.{u, u} X)
    (hF : SheafOfModules.IsFiniteType (R := structureSheafOfRings X) F) (x : X.carrier) :
    ∃ W : Opens X.carrier, x ∈ W ∧ ∃ (n : ℕ)
      (q : finiteFree (X.restrict W.isOpenEmbedding) n ⟶ (restrictModules X W).obj F), Epi q := by
  obtain ⟨σ, hσ⟩ := hF.exists_localGeneratorsData
  obtain ⟨i, hxi⟩ := ((Opens.coversTop_iff X.carrier σ.X).mp σ.coversTop).exists_mem x
  let E := sheafOfModulesEquivRestrict X (σ.X i)
  let η : SheafOfModules.unit (structureSheafOfRings (X.restrict (σ.X i).isOpenEmbedding)) ≅
      E.functor.obj (SheafOfModules.unit ((structureSheafOfRings X).over (σ.X i))) :=
    ((σ.X i).sheafOfModulesEquivOverUnit (structureSheafOfRings X)).symm
  let G := (σ.generators i).map E.functor η
  have : Finite G.I := (hσ.isFiniteType i).finite
  exact ⟨σ.X i, hxi, Nat.card G.I, ((finiteFreeIsoFree _ _).trans (SheafOfModules.freeFunctor.mapIso
    (Equiv.ulift.trans (Finite.equivFin G.I).symm).toIso)).hom ≫ G.π,
    epi_comp' (IsIso.epi_of_iso _) G.epi⟩

variable [HasDerivedCategory.{d} (OXMod.{u, u} X)]

/-- Let `K` be an `m`-pseudo-coherent object of the derived category with `Hⁱ(K) = 0` for `i > m`.
Then `Hᵐ(K)` is of finite type. -/
@[stacks 08DN "part (1)"]
theorem isFiniteType_homology_of_isPseudoCoherentFrom
    (K : DerivedCategory (OXMod.{u, u} X)) (m : ℤ) (hK : IsPseudoCoherentFrom K m)
    (hvanish : ∀ i : ℤ, m < i →
      IsZero ((DerivedCategory.homologyFunctor (OXMod.{u, u} X) i).obj K)) :
    SheafOfModules.IsFiniteType (R := structureSheafOfRings X)
      ((DerivedCategory.homologyFunctor (OXMod.{u, u} X) m).obj K) := by
  obtain ⟨C, ⟨e⟩, hC⟩ := exists_strictlyPerfect_approximation_boundedAbove K m m le_rfl hK hvanish
  let e' : C.homology m ≅ (DerivedCategory.homologyFunctor (OXMod.{u, u} X) m).obj K :=
    ((DerivedCategory.homologyFunctorFactors (OXMod.{u, u} X) m).app C).symm ≪≫
      (DerivedCategory.homologyFunctor (OXMod.{u, u} X) m).mapIso e
  refine SheafOfModules.IsFiniteType.of_iso (R := structureSheafOfRings X)
    (isFiniteType_of_exists_local_epi (C.homology m) fun x ↦ ?_) e'
  obtain ⟨U, hxU, P, hP, hPm, α, -, hα⟩ := hC x
  exact ⟨U, hxU, P.X m, hP.directSummand m,
    (P.iCyclesIso m (m + 1) (by simp) ((hPm (m + 1) (by lia)).eq_of_tgt _ _)).inv ≫
      P.homologyπ m ≫ HomologicalComplex.homologyMap α m ≫ (restrictComplexHomologyIso C U m).hom,
    inferInstance⟩

/-- An `O_X`-module of finite type, placed in degree `0`, is `0`-pseudo-coherent. -/
theorem isPseudoCoherentFrom_singleFunctor_zero_of_isFiniteType (F : OXMod.{u, u} X)
    (hF : SheafOfModules.IsFiniteType (R := structureSheafOfRings X) F) :
    IsPseudoCoherentFrom ((DerivedCategory.singleFunctor (OXMod.{u, u} X) 0).obj F) 0 := by
  refine ⟨(HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj F, fun x ↦ ?_,
    ⟨((DerivedCategory.singleFunctorIsoCompQ _ 0).app F).symm⟩⟩
  obtain ⟨W, hxW, n, q, hq⟩ := exists_epi_finiteFree_of_isFiniteType F hF x
  have h : Epi (HomologicalComplex.homologyMap
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map q) 0) :=
    (NatIso.epi_map_iff (HomologicalComplex.homologyFunctorSingleIso _ (ComplexShape.up ℤ) 0)
      q).mpr hq
  let e := (HomologicalComplex.singleMapHomologicalComplex (restrictModules.{u, u, u} X W)
    (ComplexShape.up ℤ) 0).app F
  refine ⟨W, hxW, _, isStrictlyPerfect_single ⟨n, ⟨Retract.refl _⟩⟩ 0,
    (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map q ≫ e.inv, fun j hj ↦ ?_,
    epi_homologyMap_comp _ _ 0 h (epi_homologyMap_of_iso e.symm 0)⟩
  exact isIso_homologyMap_comp _ _ j ((HomologicalComplex.isZero_single_obj_homology _ _ _ j
    hj.ne').isIso (HomologicalComplex.isZero_single_obj_homology _ _ _ j hj.ne') _)
      (isIso_homologyMap_of_iso e.symm j)

omit [HasDerivedCategory.{d} (OXMod.{u, u} X)] in
/-- Let `K` be a complex with `Hʲ(K) = 0` for `j > p`. If `Hᵖ(K)` is of finite type, then `K` is
`p`-pseudo-coherent. -/
theorem isPseudoCoherentComplexFrom_of_isFiniteType_homology
    (K : CochainComplex (OXMod.{u, u} X) ℤ) (p : ℤ)
    (hvanish : ∀ j : ℤ, p < j → IsZero (K.homology j))
    (hft : SheafOfModules.IsFiniteType (R := structureSheafOfRings X) (K.homology p)) :
    IsPseudoCoherentComplexFrom K p := by
  let := HasDerivedCategory.standard (OXMod.{u, u} X)
  have e (i : ℤ) := (DerivedCategory.homologyFunctorFactors (OXMod.{u, u} X) i).app K
  have h (i : ℤ) (hi : p < i) := (hvanish i hi).of_iso (e i)
  refine isPseudoCoherentComplexFrom_of_iso (DerivedCategory.Q.obj K) p
    (isPseudoCoherentFrom_of_isLE_homology _ p p ((DerivedCategory.isLE_iff _ _).2 h)
      fun i hi ↦ ?_) K (Iso.refl _)
  obtain rfl | hi := hi.eq_or_lt
  · rw [sub_self]
    exact isPseudoCoherentFrom_singleFunctor_zero_of_isFiniteType _
      (SheafOfModules.IsFiniteType.of_iso (R := structureSheafOfRings X) hft (e p).symm)
  · exact IsPseudoCoherent.isPseudoCoherentFrom (isPseudoCoherent_of_isZero
      ((DerivedCategory.singleFunctor _ 0).map_isZero (h i hi))) _

end AlgebraicGeometry.RingedSpace

end
