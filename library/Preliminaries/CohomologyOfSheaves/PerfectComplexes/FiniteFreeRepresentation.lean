/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/FiniteFreeRepresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.BasicProperties
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.NestedRestriction
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.SheavesOfModules.LocallyFree

/-!
# Finite free and finite locally free representatives

An object `K` of the derived category of a ringed space `X` has a finite locally free representation
if a complex that represents it locally receives quasi-isomorphisms from bounded complexes with
finite locally free terms, and a finite free representation if the terms are of the form `𝒪^{⊕ n}`.
The two conditions are equivalent, and they imply that `K` is perfect.

## Main definitions

* `AlgebraicGeometry.RingedSpace.HasFiniteLocallyFreeRepresentation`,
  `AlgebraicGeometry.RingedSpace.HasFiniteFreeRepresentation`: the two conditions.

## Main results

* `hasFiniteLocallyFreeRepresentation_iff_hasFiniteFreeRepresentation`:
  they are equivalent.
* `AlgebraicGeometry.RingedSpace.isPerfect_of_hasFiniteFreeRepresentation`: they imply that `K` is
  perfect.

## References

* [Stacks Project, Tag 0BCJ](https://stacks.math.columbia.edu/tag/0BCJ)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

namespace AlgebraicGeometry.RingedSpace

universe u d

variable {X : RingedSpace.{u, u}}

/-! ### Finite free modules are finite locally free -/

/-- The module `𝒪_X^{⊕ n}` is the free module on `n` elements. -/
def finiteFreeIsoFree (X : RingedSpace.{u, u}) (n : ℕ) :
    finiteFree X n ≅
      SheafOfModules.free (R := structureSheafOfRings X) (ULift.{u} (Fin n)) :=
  (biproduct.whiskerEquiv (Equiv.ulift.{u, 0}.symm : Fin n ≃ ULift.{u} (Fin n))
      (fun _ ↦ Iso.refl _)).trans
    (biproduct.isoCoproduct (fun _ : ULift.{u} (Fin n) ↦ structureModule X))

/-- The images of generating sections under an epimorphism are generating sections, with structure
map `σ.π ≫ p`. -/
def generatingSectionsComp {V : Opens X.carrier}
    {A B : _root_.SheafOfModules.{u} ((structureSheafOfRings X).over V)}
    (σ : A.GeneratingSections) (p : A ⟶ B) [Epi p] : B.GeneratingSections where
  I := σ.I
  s := B.freeHomEquiv (σ.π ≫ p)
  epi := by
    rw [Equiv.symm_apply_apply]
    have hσ : Epi σ.π := σ.epi
    infer_instance

/-- A morphism equal to an isomorphism is an isomorphism. -/
theorem isIso_of_hom_eq {V : Opens X.carrier}
    {A B : _root_.SheafOfModules.{u} ((structureSheafOfRings X).over V)} {f g : A ⟶ B}
    (h : f = g) (hg : IsIso g) : IsIso f := by
  rw [h]
  exact hg

/-- The structure map of `generatingSectionsComp` is `σ.π ≫ p`. -/
theorem generatingSectionsComp_π {V : Opens X.carrier}
    {A B : _root_.SheafOfModules.{u} ((structureSheafOfRings X).over V)}
    (σ : A.GeneratingSections) (p : A ⟶ B) [Epi p] :
    (generatingSectionsComp σ p).π = σ.π ≫ p :=
  B.freeHomEquiv.symm_apply_apply _

/-- If the generating sections are finite, then so are their images under an epimorphism. -/
theorem generatingSectionsComp_isFiniteType {V : Opens X.carrier}
    {A B : _root_.SheafOfModules.{u} ((structureSheafOfRings X).over V)}
    (σ : A.GeneratingSections) (p : A ⟶ B) [Epi p] (hσ : σ.IsFiniteType) :
    (generatingSectionsComp σ p).IsFiniteType :=
  ⟨hσ.finite⟩

/-- A module isomorphic to a finite locally free module is finite locally free. -/
theorem isFiniteLocallyFree_of_iso {M N : OXMod.{u, u} X} (e : M ≅ N)
    (hN : SheafOfModules.IsFiniteLocallyFree.{u, u, u} (R := structureSheafOfRings X) N) :
    SheafOfModules.IsFiniteLocallyFree.{u, u, u} (R := structureSheafOfRings X) M := by
  obtain ⟨q, hq, hfinite⟩ := hN.exists_isFiniteLocallyFreeData
  constructor
  refine ⟨({ I := q.I
             X := q.X
             coversTop := q.coversTop
             generators := fun i ↦ generatingSectionsComp (q.generators i)
               (e.inv.over (q.X i)) } :
            _root_.SheafOfModules.LocalGeneratorsData.{u} M), ?_, ?_⟩
  · constructor
    intro i
    change IsIso (generatingSectionsComp (q.generators i) (e.inv.over (q.X i))).π
    have hiso : IsIso (q.generators i).π := hq.isIso i
    have hover : IsIso (e.inv.over (q.X i)) := inferInstance
    exact isIso_of_hom_eq
      (generatingSectionsComp_π (q.generators i) (e.inv.over (q.X i)))
      (IsIso.comp_isIso' hiso hover)
  · constructor
    intro i
    exact generatingSectionsComp_isFiniteType _ _ (hfinite.isFiniteType i)

/-- The module `𝒪_X^{⊕ n}` is finite locally free. -/
theorem isFiniteLocallyFree_finiteFree (X : RingedSpace.{u, u}) (n : ℕ) :
    SheafOfModules.IsFiniteLocallyFree.{u, u, u} (R := structureSheafOfRings X)
      (finiteFree X n) := by
  have hfree : SheafOfModules.IsFiniteLocallyFree.{u, u, u} (R := structureSheafOfRings X)
      (SheafOfModules.free (R := structureSheafOfRings X) (ULift.{u} (Fin n))) := by
    constructor
    refine ⟨(SheafOfModules.free.generatingSections
        (R := structureSheafOfRings X) (ULift.{u} (Fin n))).localGeneratorsData,
      inferInstance, ?_⟩
    constructor
    intro _
    exact ⟨inferInstanceAs (Finite (ULift.{u} (Fin n)))⟩
  exact isFiniteLocallyFree_of_iso (finiteFreeIsoFree X n) hfree

/-! ### Local charts for a finite locally free module -/

/-- A finite locally free module is free of finite rank on a neighbourhood of every point. -/
theorem exists_free_iso_over_near {M : OXMod.{u, u} X}
    (hM : SheafOfModules.IsFiniteLocallyFree.{u, u, u} (R := structureSheafOfRings X) M)
    (x : X.carrier) :
    ∃ U : Opens X.carrier, x ∈ U ∧ ∃ n : ℕ,
      Nonempty (M.over U ≅ SheafOfModules.free
        (R := (structureSheafOfRings X).over U) (ULift.{u} (Fin n))) := by
  classical
  obtain ⟨q, hq, hfinite⟩ := hM.exists_isFiniteLocallyFreeData
  obtain ⟨i, hxi⟩ := IsOpenCover.exists_mem
    ((Opens.coversTop_iff X.carrier q.X).mp q.coversTop) x
  let G := q.generators i
  let _ : G.IsFiniteType := hfinite.isFiniteType i
  let _ : IsIso G.π := hq.isIso i
  let _ : Fintype G.I := Fintype.ofFinite G.I
  refine ⟨q.X i, hxi, Fintype.card G.I, ⟨(asIso G.π).symm.trans
    ((SheafOfModules.freeFunctor (R := (structureSheafOfRings X).over (q.X i))).mapIso
      (Equiv.toIso ?_))⟩⟩
  exact
    { toFun := fun j ↦ ⟨Fintype.equivFin G.I j⟩
      invFun := fun j ↦ (Fintype.equivFin G.I).symm j.down
      left_inv := fun j ↦ (Fintype.equivFin G.I).left_inv j
      right_inv := fun j ↦ by cases j; simp }

/-- A module that is free of rank `n` on an open is so on every smaller open. -/
theorem nonempty_free_iso_over_of_le (M : OXMod.{u, u} X) {U V : Opens X.carrier}
    (h : V ≤ U) (n : ℕ)
    (e : M.over U ≅ SheafOfModules.free
      (R := (structureSheafOfRings X).over U) (ULift.{u} (Fin n))) :
    Nonempty (M.over V ≅ SheafOfModules.free
      (R := (structureSheafOfRings X).over V) (ULift.{u} (Fin n))) := by
  let F := SheafOfModules.overMap (structureSheafOfRings X) (homOfLE h)
  let η := SheafOfModules.overMapUnitIso (R := structureSheafOfRings X) (homOfLE h)
  exact ⟨((SheafOfModules.overFunctorMap (structureSheafOfRings X) (homOfLE h)).app M).symm ≪≫
    F.mapIso e ≪≫ (SheafOfModules.mapFreeIso F (ULift.{u} (Fin n)) η).symm⟩

/-- The restriction of a zero module to an open is the free module of rank zero. -/
private theorem nonempty_over_iso_free_of_isZero {M : OXMod.{u, u} X} (hM : IsZero M)
    (V : Opens X.carrier) :
    Nonempty (M.over V ≅ SheafOfModules.free
      (R := (structureSheafOfRings X).over V) (ULift.{u} (Fin 0))) := by
  let Z := SheafOfModules.free (R := (structureSheafOfRings X).over V) (ULift.{u} (Fin 0))
  have (Y : SheafOfModules ((structureSheafOfRings X).over V)) : Unique (Z ⟶ Y) :=
    { default := 0
      uniq := fun f ↦ (SheafOfModules.freeHomEquiv Y).injective
        (funext fun i ↦ isEmptyElim i.down) }
  exact ⟨IsZero.iso (Functor.map_isZero
    (SheafOfModules.overFunctor (structureSheafOfRings X) V) hM)
    ((isZero_zero _).of_iso ((IsInitial.ofUnique Z).uniqueUpToIso (isZero_zero _).isInitial))⟩

/-- The terms of a bounded complex of finite locally free modules are free of finite rank on a
common neighbourhood of every point. -/
theorem exists_free_iso_over_of_bounded (P : CochainComplex (OXMod.{u, u} X) ℤ)
    (hbounded : {j : ℤ | ¬ IsZero (P.X j)}.Finite)
    (hterms : ∀ j : ℤ,
      SheafOfModules.IsFiniteLocallyFree.{u, u, u} (R := structureSheafOfRings X) (P.X j))
    (x : X.carrier) :
    ∃ V : Opens X.carrier, x ∈ V ∧ ∀ j : ℤ, ∃ n : ℕ,
      Nonempty ((P.X j).over V ≅ SheafOfModules.free
        (R := (structureSheafOfRings X).over V) (ULift.{u} (Fin n))) := by
  classical
  let S : Finset ℤ := hbounded.toFinset
  let J := {j : ℤ // j ∈ S}
  have hcharts : ∀ j : J, ∃ V : Opens X.carrier, x ∈ V ∧ ∃ n : ℕ,
      Nonempty ((P.X j.1).over V ≅ SheafOfModules.free
        (R := (structureSheafOfRings X).over V) (ULift.{u} (Fin n))) :=
    fun j ↦ exists_free_iso_over_near (hterms j.1) x
  choose V hV n hchart using hcharts
  refine ⟨⨅ j : J, V j, ?_, fun j ↦ ?_⟩
  · have hcoe :
        ((⨅ j : J, V j : Opens X.carrier) : Set X.carrier) = ⋂ j : J, (V j : Set _) := by
      simp only [Opens.coe_iInf]
    change x ∈ ((⨅ j : J, V j : Opens X.carrier) : Set X.carrier)
    rw [hcoe]
    exact Set.mem_iInter.mpr hV
  · by_cases hj : j ∈ S
    · exact ⟨n ⟨j, hj⟩, nonempty_free_iso_over_of_le (P.X j)
        (iInf_le (fun k : J ↦ V k) ⟨j, hj⟩) (n ⟨j, hj⟩) (Classical.choice (hchart ⟨j, hj⟩))⟩
    · have hz : IsZero (P.X j) := by
        by_contra hnz
        exact (by simpa [S] using hj : j ∉ {j : ℤ | ¬ IsZero (P.X j)}) hnz
      exact ⟨0, nonempty_over_iso_free_of_isZero hz _⟩

/-! ### Free modules on an open subspace -/

/-- A module that is free of rank `n` over `U` restricts to `𝒪^{⊕ n}` on the open subspace `U`. -/
theorem nonempty_restrictModules_obj_iso_finiteFree (M : OXMod.{u, u} X) (U : Opens X.carrier)
    (n : ℕ)
    (e : M.over U ≅ SheafOfModules.free
      (R := (structureSheafOfRings X).over U) (ULift.{u} (Fin n))) :
    Nonempty ((AlgebraicGeometry.RingedSpace.restrictModules X U).obj M ≅
      finiteFree (X.restrict U.isOpenEmbedding) n) := by
  let F := (sheafOfModulesEquivRestrict X U).functor
  let _ : PreservesColimitsOfSize.{u, u} F := Functor.instPreservesColimitsOfSizeOfIsLeftAdjoint _
  exact ⟨(restrictModulesIsoOverComp X U).symm.app M ≪≫
    F.mapIso e ≪≫
      (SheafOfModules.mapFreeIso F (ULift.{u} (Fin n))
        (U.sheafOfModulesEquivOverUnit (structureSheafOfRings X))).symm ≪≫
        (finiteFreeIsoFree (X.restrict U.isOpenEmbedding) n).symm⟩

/-- The comparison functor of two corresponding opens sends `𝒪^{⊕ n}` to `𝒪^{⊕ n}`. -/
def CorrespondingOpens.finiteFreeIso {U : Opens X.carrier} (D : CorrespondingOpens X U) (n : ℕ) :
    D.compare.obj (finiteFree D.subspace n) ≅ finiteFree D.basespace n :=
  letI : PreservesFiniteBiproducts D.compare := Functor.preservesFiniteBiproductsOfAdditive _
  D.compare.mapBiproduct (fun _ : Fin n ↦ structureModule D.subspace) ≪≫
    biproduct.mapIso fun _ ↦ D.unitIso

/-- The identification of modules on `(X|_U)|_V` with modules on the image of `V` in `X` sends
`𝒪^{⊕ n}` to `𝒪^{⊕ n}`. -/
def nestedFiniteFreeIso (U : Opens X.carrier)
    (V : Opens (X.restrict U.isOpenEmbedding).carrier) (n : ℕ) :
    (CorrespondingOpens.ofSub U V).compare.obj
        (finiteFree ((X.restrict U.isOpenEmbedding).restrict V.isOpenEmbedding) n) ≅
      finiteFree (X.restrict (U.isOpenEmbedding.functor.obj V).isOpenEmbedding) n :=
  (CorrespondingOpens.ofSub U V).finiteFreeIso n

/-! ### The two notions of local representation -/

/-- The object `K` is represented by a complex that on the members of an open cover receives
quasi-isomorphisms from bounded complexes with finite locally free terms. -/
def HasFiniteLocallyFreeRepresentation [HasDerivedCategory.{d} (OXMod.{u, u} X)]
    (K : DerivedCategory (OXMod.{u, u} X)) : Prop :=
  ∃ E : CochainComplex (OXMod.{u, u} X) ℤ,
    Nonempty (DerivedCategory.Q.obj E ≅ K) ∧
      ∃ (I : Type u) (U : I → Opens X.carrier), iSup U = ⊤ ∧
        ∀ i : I,
          ∃ P : CochainComplex (OXMod.{u, u} (X.restrict (U i).isOpenEmbedding)) ℤ,
            {j : ℤ | ¬ IsZero (P.X j)}.Finite ∧
              (∀ j : ℤ, SheafOfModules.IsFiniteLocallyFree.{u, u, u}
                (R := structureSheafOfRings (X.restrict (U i).isOpenEmbedding)) (P.X j)) ∧
                ∃ f : P ⟶ restrictComplex E (U i), QuasiIso f

/-- The object `K` is represented by a complex that on the members of an open cover receives
quasi-isomorphisms from bounded complexes with terms of the form `𝒪^{⊕ n}`. -/
def HasFiniteFreeRepresentation [HasDerivedCategory.{d} (OXMod.{u, u} X)]
    (K : DerivedCategory (OXMod.{u, u} X)) : Prop :=
  ∃ E : CochainComplex (OXMod.{u, u} X) ℤ,
    Nonempty (DerivedCategory.Q.obj E ≅ K) ∧
      ∃ (I : Type u) (U : I → Opens X.carrier), iSup U = ⊤ ∧
        ∀ i : I,
          ∃ P : CochainComplex (OXMod.{u, u} (X.restrict (U i).isOpenEmbedding)) ℤ,
            {j : ℤ | ¬ IsZero (P.X j)}.Finite ∧
              (∀ j : ℤ, ∃ n : ℕ,
                Nonempty (P.X j ≅ finiteFree (X.restrict (U i).isOpenEmbedding) n)) ∧
                ∃ f : P ⟶ restrictComplex E (U i), QuasiIso f

/-- If `E` receives near `x` a quasi-isomorphism from a bounded complex of finite locally free
modules, then it receives near `x` one from a bounded complex with terms of the form `𝒪^{⊕ n}`. -/
private theorem exists_finiteFree_model_near {E : CochainComplex (OXMod.{u, u} X) ℤ} {x : X.carrier}
    (h : ∃ U : Opens X.carrier, x ∈ U ∧
      ∃ P : CochainComplex (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ,
        {j : ℤ | ¬ IsZero (P.X j)}.Finite ∧
          (∀ j : ℤ, SheafOfModules.IsFiniteLocallyFree.{u, u, u}
            (R := structureSheafOfRings (X.restrict U.isOpenEmbedding)) (P.X j)) ∧
            ∃ g : P ⟶ restrictComplex E U, QuasiIso g) :
    ∃ W : Opens X.carrier, x ∈ W ∧
      ∃ Q : CochainComplex (OXMod.{u, u} (X.restrict W.isOpenEmbedding)) ℤ,
        {j : ℤ | ¬ IsZero (Q.X j)}.Finite ∧
          (∀ j : ℤ, ∃ n : ℕ, Nonempty (Q.X j ≅ finiteFree (X.restrict W.isOpenEmbedding) n)) ∧
            ∃ f : Q ⟶ restrictComplex E W, QuasiIso f := by
  obtain ⟨U, hx, P, hP, hterms, g, hg⟩ := h
  obtain ⟨V, hxV, hV⟩ := exists_free_iso_over_of_bounded P hP hterms ⟨x, hx⟩
  refine ⟨U.isOpenEmbedding.functor.obj V, ⟨⟨x, hx⟩, hxV, rfl⟩,
    nestedComplex U V (restrictComplex P V), hP.subset fun j hj hz ↦ hj ?_, fun j ↦ ?_,
    exists_quasiIso_nestedComplex_restrictComplex U V E g hg⟩
  · exact (CorrespondingOpens.ofSub U V).compare.map_isZero
      (Functor.map_isZero (restrictModules (X.restrict U.isOpenEmbedding) V) hz)
  · obtain ⟨n, ⟨eV⟩⟩ := hV j
    exact ⟨n, ⟨(CorrespondingOpens.ofSub U V).compare.mapIso (Classical.choice
      (nonempty_restrictModules_obj_iso_finiteFree (P.X j) V n eV)) ≪≫ nestedFiniteFreeIso U V n⟩⟩

/-- An object of the derived category has a finite locally free representation if and only if it has
a finite free representation. -/
theorem hasFiniteLocallyFreeRepresentation_iff_hasFiniteFreeRepresentation
    [HasDerivedCategory.{d} (OXMod.{u, u} X)] (K : DerivedCategory (OXMod.{u, u} X)) :
    HasFiniteLocallyFreeRepresentation K ↔ HasFiniteFreeRepresentation K := by
  constructor
  · rintro ⟨E, hEK, I, U, hU, hmodels⟩
    choose W hxW hW using fun x : X.carrier ↦ exists_finiteFree_model_near (E := E) (x := x) (by
      obtain ⟨i, hxi⟩ := IsOpenCover.exists_mem hU x
      exact ⟨U i, hxi, hmodels i⟩)
    exact ⟨E, hEK, X.carrier, W, top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxW x⟩, hW⟩
  · rintro ⟨E, hEK, I, U, hU, hmodels⟩
    refine ⟨E, hEK, I, U, hU, fun i ↦ ?_⟩
    obtain ⟨P, hbounded, hterms, f, hf⟩ := hmodels i
    refine ⟨P, hbounded, fun j ↦ ?_, f, hf⟩
    obtain ⟨n, hiso⟩ := hterms j
    exact isFiniteLocallyFree_of_iso (Classical.choice hiso)
      (isFiniteLocallyFree_finiteFree (X.restrict (U i).isOpenEmbedding) n)

/-- An object of the derived category with a finite free representation is perfect. See also
[SGA 6, Expose I, 4.8]. -/
theorem isPerfect_of_hasFiniteFreeRepresentation [HasDerivedCategory.{d} (OXMod.{u, u} X)]
    {K : DerivedCategory (OXMod.{u, u} X)} (h : HasFiniteFreeRepresentation K) :
    IsPerfect K := by
  obtain ⟨E, hEK, I, U, hU, hmodels⟩ := h
  refine ⟨E, ⟨I, U, hU, fun i ↦ ?_⟩, hEK⟩
  obtain ⟨P, hbounded, hterms, f, hf⟩ := hmodels i
  refine ⟨P, ⟨hbounded, fun j ↦ ?_⟩, f, hf⟩
  obtain ⟨n, ⟨e⟩⟩ := hterms j
  exact (isDirectSummandOfFiniteFree_iff_retract _).mpr ⟨n, ⟨⟨e.hom, e.inv, by simp⟩⟩⟩

end AlgebraicGeometry.RingedSpace

end
