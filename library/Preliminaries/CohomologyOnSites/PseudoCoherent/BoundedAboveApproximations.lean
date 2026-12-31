/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherentSites/BoundedLocalApproximationsGeneral.lean,
StacksFrontier/AlgebraicGeometry/PseudoCoherentSites/CyclesLiftGeneral.lean,
StacksFrontier/AlgebraicGeometry/PseudoCoherentSites/TopCohomologyFinitenessGeneral.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/PseudoCoherent/LocalApproximationWithCone.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; proofs through the local vanishing
and lifting of maps from strictly perfect complexes (Tags 08FP, 08FQ) in place of inductions;
docstrings.
-/
module

public import Mathlib.CategoryTheory.Sites.CoversTop.Over
public import Preliminaries.DerivedCategories.HomFromSingleOfCycles
public import Preliminaries.CohomologyOnSites.PseudoCoherent.Representatives
public import Preliminaries.DerivedCategories.DerivedCategory.MappingConeApproximation
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType

/-!
# Pseudo-coherent complexes whose cohomology is bounded above

Let `(C, O)` be a ringed site and `K` a complex of `O`-modules without cohomology above the degree
`a`. If `K` is `m`-pseudo-coherent with `m ≤ a`, then it has locally strictly perfect approximations
without terms above `a`. For `m = a` this shows that `K` is `a`-pseudo-coherent if and only if
`H^a(K)` is of finite type.

## Main results

* `AlgebraicGeometry.RingedSite.exists_isApproximation_of_isZero_homology`: the approximations.
* `AlgebraicGeometry.RingedSite.isFiniteType_homology`,
  `AlgebraicGeometry.RingedSite.isPseudoCoherentComplexFrom_of_isFiniteType_homology`: the two
  directions of the criterion.

## References

* [Stacks Project, Tag 08FX](https://stacks.math.columbia.edu/tag/08FX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CochainComplex
open DCAG.SheafOfModules.LocalCokernel
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u v w d

/-- Let `ι : Q ⟶ P` be a null-homotopic morphism of complexes that is an isomorphism in the degrees
`≥ a + 1`. Then `Z^a(P)` is a retract of `P^a`. -/
theorem CochainComplex.nonempty_retract_cycles_of_homotopy {A : Type*} [Category* A] [Abelian A]
    {P Q : CochainComplex A ℤ} {ι : Q ⟶ P} (h : Homotopy ι 0) (a : ℤ)
    (hι : ∀ i, a + 1 ≤ i → IsIso (ι.f i)) : Nonempty (Retract (P.cycles a) (P.X a)) := by
  have := hι _ le_rfl
  have := hι (a + 1 + 1) (by lia)
  let s := inv (ι.f (a + 1)) ≫ h.hom (a + 1) a
  have h1 : ι.f (a + 1) = Q.d (a + 1) (a + 1 + 1) ≫ h.hom (a + 1 + 1) (a + 1) +
      h.hom (a + 1) a ≫ P.d a (a + 1) := by
    simpa [dNext_eq h.hom (show (ComplexShape.up ℤ).Rel (a + 1) (a + 1 + 1) by simp),
      prevD_eq h.hom (show (ComplexShape.up ℤ).Rel a (a + 1) by simp)] using h.comm (a + 1)
  have h2 : inv (ι.f (a + 1)) ≫ Q.d (a + 1) (a + 1 + 1) =
      P.d (a + 1) (a + 1 + 1) ≫ inv (ι.f (a + 1 + 1)) := by simp
  have hs : P.d a (a + 1) ≫ s ≫ P.d a (a + 1) = P.d a (a + 1) := by
    have h3 : h.hom (a + 1) a ≫ P.d a (a + 1) =
        ι.f (a + 1) - Q.d (a + 1) (a + 1 + 1) ≫ h.hom (a + 1 + 1) (a + 1) := by rw [h1]; abel
    simp [s, h3, reassoc_of% h2]
  refine ⟨P.iCycles a, P.liftCycles (𝟙 _ - P.d a (a + 1) ≫ s) (a + 1) (by simp) (by simp [hs]), ?_⟩
  simp [← cancel_mono (P.iCycles a)]

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, v, w})
  [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{w}]
  [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

attribute [local instance] ovFunctorLimits ovFunctorColimits overMapLimits overMapColimits
  iterHasSheafify iterWEq iterHasSheafifyAll iterWEqAll

variable {X} {K : CochainComplex (SheafOfModules.{w} (ringSheaf X.O)) ℤ}

/-- If `H^i(K) = 0`, then `H^i(K|_U) = 0`. -/
theorem isZero_homology_restrictComplex (U : X.C) {i : ℤ}
    (h : IsZero (K.homology i)) : IsZero ((X.restrictComplex K U).homology i) :=
  ((SheafOfModules.overFunctor.{w} (ringSheaf X.O) U).map_isZero h).of_iso
    ((K.sc i).mapHomologyIso (SheafOfModules.overFunctor.{w} (ringSheaf X.O) U))

/-! ### Approximations without terms above a degree -/

omit [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- Let `P` be a strictly perfect complex of `O|_V`-modules without cohomology above `a`. Then the
inclusion of its stupid truncation in the degrees `≥ a + 1` is null-homotopic on a covering of `V`.
-/
theorem exists_coveringSieve_homotopy_ιStupidTrunc_zero {V : X.C} {a : ℤ}
    {P : CochainComplex (SheafOfModules.{w} ((ringSheaf X.O).over V)) ℤ}
    (hP : IsStrictlyPerfect ((ringSheaf X.O).over V) P) (h0 : ∀ i, a < i → IsZero (P.homology i)) :
    ∃ S : Sieve V, S ∈ X.J V ∧ ∀ ⦃W : X.C⦄ (g : W ⟶ V), S g → Nonempty (Homotopy
      (((SheafOfModules.overMap.{w} (ringSheaf X.O) g).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (P.ιStupidTrunc (ComplexShape.embeddingUpIntGE (a + 1)))) 0) :=
  SheafOfModules.exists_coveringSieve_homotopy_zero (hP.stupidTrunc _) (a + 1)
    (P.isZero_X_stupidTrunc_embeddingUpIntGE _)
    (fun i hi ↦ (P.exactAt_iff_isZero_homology i).2 (h0 i (by lia))) _

/-- Let `P` be a strictly perfect approximation of `K|_V` in the degrees `≥ m`, and let `K|_V` have
no cohomology above `a ≥ m`. Then `V` has a covering by objects `W` such that `K|_W` has a strictly
perfect approximation in the degrees `≥ m` without terms above `a`. -/
theorem HasStrictlyPerfectApproximation.exists_isApproximation {V : X.C} {m a : ℤ} (hma : m ≤ a)
    (h : X.HasStrictlyPerfectApproximation K m V) (h0 : ∀ i, a < i → IsZero (K.homology i)) :
    ∃ S : Sieve V, S ∈ X.J V ∧ ∀ ⦃W : X.C⦄ (g : W ⟶ V), S g →
      ∃ P : CochainComplex (SheafOfModules.{w} ((ringSheaf X.O).over W)) ℤ,
        IsStrictlyPerfect ((ringSheaf X.O).over W) P ∧ (∀ i, a < i → IsZero (P.X i)) ∧
          ∃ α : P ⟶ X.restrictComplex K W, IsApproximation α m := by
  obtain ⟨P, hP, α, hα⟩ := h
  obtain ⟨S, hS, h⟩ := exists_coveringSieve_homotopy_ιStupidTrunc_zero (a := a) hP fun i hi ↦
    have := hα.1 i (by lia)
    (isZero_homology_restrictComplex V (h0 i hi)).of_iso
      (asIso (HomologicalComplex.homologyMap α i))
  refine ⟨S, hS, fun W g hg ↦ ?_⟩
  obtain ⟨H⟩ := h g hg
  let G := SheafOfModules.overMap.{w} (ringSheaf X.O) g
  have hP' := SheafOfModules.isStrictlyPerfect_overMap _ g hP
  obtain ⟨r⟩ := nonempty_retract_cycles_of_homotopy H a fun i hi ↦
    have := P.isIso_ιStupidTrunc_embeddingUpIntGE_f _ i hi
    inferInstanceAs (IsIso (G.map ((P.ιStupidTrunc _).f i)))
  exact hP'.exists_isApproximation_truncLE hma
    (fun i hi ↦ isZero_homology_restrictComplex W (h0 i hi)) ((hα.map G).comp_iso
      ((DCAG.SheafOfModules.overFunctorMapComplexIso.{w} (ringSheaf X.O) g).app K))
    (.of_retract r (hP'.termDirectSummand a))

/-- Let `K` be an `m`-pseudo-coherent complex without cohomology above `a ≥ m`. Then every object
has a covering by objects `V` such that `K|_V` has a strictly perfect approximation in the degrees
`≥ m` without terms above `a`. -/
theorem exists_isApproximation_of_isZero_homology {m a : ℤ} (hma : m ≤ a)
    (hK : X.IsPseudoCoherentComplexFrom K m) (h0 : ∀ i, a < i → IsZero (K.homology i)) (U : X.C) :
    ∃ S : Presieve U, Sieve.generate S ∈ X.J U ∧ ∀ ⦃V : X.C⦄ (f : V ⟶ U), S f →
      ∃ P : CochainComplex (SheafOfModules.{w} ((ringSheaf X.O).over V)) ℤ,
        IsStrictlyPerfect ((ringSheaf X.O).over V) P ∧ (∀ i, a < i → IsZero (P.X i)) ∧
          ∃ α : P ⟶ X.restrictComplex K V, IsApproximation α m := by
  obtain ⟨S, hS, h⟩ := hK U
  choose! T hT h using fun V (f : V ⟶ U) (hf : (Sieve.generate S) f) ↦
    have ⟨_, a, b, hb, _⟩ := hf
    HasStrictlyPerfectApproximation.exists_isApproximation hma
      (HasStrictlyPerfectApproximation.of_hom X (h b hb) a) h0
  refine ⟨(Sieve.bind (Sieve.generate S) fun V f _ ↦ T V f).arrows, ?_, ?_⟩
  · rw [Sieve.generate_sieve]
    exact X.J.bind_covering hS fun V f hf ↦ hT V f hf
  · rintro W _ ⟨V, g, f, hf, hg, rfl⟩
    exact h V f hf g hg

omit [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- Let `K` be an `m`-pseudo-coherent complex. Then every object has a covering by objects `V` such
that `K|_V` has a strictly perfect approximation in the degrees `≥ m` without terms below `m`, whose
cone has no cohomology in the degrees `≥ m`. -/
theorem exists_isApproximation_mappingCone {m : ℤ} (hK : X.IsPseudoCoherentComplexFrom K m)
    (U : X.C) :
    ∃ S : Presieve U, Sieve.generate S ∈ X.J U ∧ ∀ ⦃V : X.C⦄ (f : V ⟶ U), S f →
      ∃ P : CochainComplex (SheafOfModules.{w} ((ringSheaf X.O).over V)) ℤ,
        IsStrictlyPerfect ((ringSheaf X.O).over V) P ∧ (∀ i, i < m → IsZero (P.X i)) ∧
          ∃ α : P ⟶ X.restrictComplex K V, IsApproximation α m ∧
            ∀ i, m ≤ i → IsZero ((mappingCone α).homology i) := by
  obtain ⟨S, hS, h⟩ := hK U
  refine ⟨S, hS, fun V f hf ↦ ?_⟩
  obtain ⟨P, hP, α, hα⟩ := h f hf
  have hα := (isApproximation_ιStupidTrunc P m).comp hα
  let _ := HasDerivedCategory.standard (SheafOfModules.{w} ((ringSheaf X.O).over V))
  exact ⟨_, hP.stupidTrunc m, P.isZero_X_stupidTrunc_embeddingUpIntGE m, _, hα,
    isZero_homology_mappingCone_of_approximation _ m hα.1 hα.2⟩

/-! ### The top cohomology -/

omit [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- Suppose that `K|_U` has no cohomology above `p` and that `H^p(K|_U)` is a quotient of a direct
summand `A` of a finite free module. Then the objects over which `K` has a strictly perfect
approximation in the degrees `≥ p` cover `U`. -/
theorem approximationSieve_mem_of_epi {U : X.C} {p : ℤ}
    (h : ∀ j, p < j → IsZero ((X.restrictComplex K U).homology j))
    {A : SheafOfModules.{w} ((ringSheaf X.O).over U)}
    (hA : IsDirectSummandOfFiniteFree ((ringSheaf X.O).over U) A)
    (u : A ⟶ (X.restrictComplex K U).homology p) [Epi u] : X.approximationSieve K p U ∈ X.J U := by
  let L := X.restrictComplex K U
  let f := L.πTruncGE p
  have hf (j : ℤ) (hj : p ≤ j) : IsIso (HomologicalComplex.homologyMap f j) :=
    (quasiIsoAt_iff_isIso_homologyMap f j).1 (L.quasiIsoAt_πTruncGE p j hj)
  have := hf p le_rfl
  have : IsIso ((L.truncGE p).homologyπ p) := (L.truncGE p).isIso_homologyπ (p - 1) p (by simp)
    (((L.truncGE p).isZero_of_isStrictlyGE p (p - 1) (by lia)).eq_of_src _ _)
  let c := u ≫ HomologicalComplex.homologyMap f p ≫ inv ((L.truncGE p).homologyπ p)
  have hα : IsApproximation (homFromSingleOfCycles _ p c) p :=
    ⟨fun j hj ↦ have := hf j hj.le
      (HomologicalComplex.isZero_single_obj_homology _ p A j hj.ne').isIso ((h j hj).of_iso
        (asIso (HomologicalComplex.homologyMap f j)).symm) _,
    epi_homologyMap_homFromSingleOfCycles _ p c (by
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, epi_comp_iff_of_epi, c]
      infer_instance)⟩
  have hA := isStrictlyPerfect_single hA p
  have hf' : IsApproximation f (p - 1) := ⟨fun j hj ↦ hf j (by lia),
    ((L.truncGE p).isZero_of_isGE p (p - 1) (by lia)).epi _⟩
  obtain ⟨S, hS, h⟩ := SheafOfModules.exists_coveringSieve_lift_homotopy hA p
    (fun j hj ↦ HomologicalComplex.isZero_single_obj_X _ p A j hj.ne) f (hf'.mono (by lia))
    (homFromSingleOfCycles _ p c)
  refine X.J.superset_covering (fun V g hg ↦ ?_) hS
  obtain ⟨β, ⟨H⟩⟩ := h g hg
  let G := SheafOfModules.overMap.{w} (ringSheaf X.O) g
  exact X.hasStrictlyPerfectApproximation_of_overMap g
    (SheafOfModules.isStrictlyPerfect_overMap _ g hA)
    β (((hα.map G).of_homotopy H.symm).of_comp_of_isIso fun j hj ↦ (hf'.map G).1 j (by lia))

/-- A complex without cohomology above `p` whose cohomology `H^p` is of finite type is
`p`-pseudo-coherent. -/
theorem isPseudoCoherentComplexFrom_of_isFiniteType_homology (p : ℤ)
    (h : ∀ j, p < j → IsZero (K.homology j)) (hp : (K.homology p).IsFiniteType) :
    X.IsPseudoCoherentComplexFrom K p := by
  obtain ⟨I, Y, hY, hσ⟩ :=
    (DCAG.SheafOfModules.isFiniteType_iff_exists_cover_finite_generators (K.homology p)).1 hp
  refine X.isPseudoCoherentComplexFrom_of_coversTop K p hY fun i ↦ ?_
  obtain ⟨σ, hσ⟩ := hσ i
  have := hσ.finite
  let e := (K.sc p).mapHomologyIso (SheafOfModules.overFunctor.{w} (ringSheaf X.O) (Y i))
  let u : _ ⟶ (X.restrictComplex K (Y i)).homology p := σ.π ≫ e.inv
  have : Epi u := epi_comp' σ.epi (@IsIso.epi_of_iso _ _ _ _ e.inv e.isIso_inv)
  exact approximationSieve_mem_of_epi (fun j hj ↦ isZero_homology_restrictComplex _ (h j hj))
      (.free σ.I) u

/-- **Tag 08FX, the top cohomology.**  Let `E` be an `m`-pseudo-coherent object of `D(O)` without
cohomology above `m`.  Then `H^m(E)` is of finite type. -/
@[stacks 08FX "the top cohomology"]
theorem isFiniteType_homology [HasDerivedCategory.{d} (SheafOfModules.{w} (ringSheaf X.O))]
    (E : DerivedCategory (SheafOfModules.{w} (ringSheaf X.O))) (m : ℤ)
      (hE : X.IsPseudoCoherentFrom E m)
    (h : ∀ i, m < i → IsZero ((DerivedCategory.homologyFunctor _ i).obj E)) :
    ((DerivedCategory.homologyFunctor _ m).obj E).IsFiniteType := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hE
  let e (i : ℤ) := (DerivedCategory.homologyFunctorFactors _ i).symm.app K ≪≫
    (DerivedCategory.homologyFunctor _ i).mapIso e
  choose S hS h using exists_isApproximation_of_isZero_homology le_rfl hK
    fun i hi ↦ (h i hi).of_iso (e i)
  refine (DCAG.SheafOfModules.isFiniteType_iff_exists_cover_finite_generators _).2
    ⟨{V : X.C // ∃ U, ∃ f : V ⟶ U, S U f}, Subtype.val, fun U ↦ X.J.superset_covering
      ((Sieve.generate_le_iff _ _).2 fun Z f hf ↦ ⟨⟨Z, U, f, hf⟩, ⟨𝟙 Z⟩⟩) (hS U),
        fun ⟨V, U, f, hf⟩ ↦ ?_⟩
  obtain ⟨P, hP, hP0, α, -, hα⟩ := h U f hf
  obtain ⟨n, i, r, hir⟩ := (isDirectSummandOfFiniteFree_iff_free _ _).1 (hP.termDirectSummand m)
  have : IsSplitEpi r := .mk' ⟨i, hir⟩
  have : IsIso (P.iCycles m) :=
    P.isIso_iCycles m (m + 1) (by simp) ((hP0 (m + 1) (by lia)).eq_of_tgt _ _)
  let F := SheafOfModules.overFunctor.{w} (ringSheaf X.O) V
  let i := (K.sc m).mapHomologyIso F ≪≫ F.mapIso (e m)
  let u := r ≫ inv (P.iCycles m) ≫ P.homologyπ m ≫ HomologicalComplex.homologyMap α m ≫ i.hom
  have : Epi u := epi_comp' inferInstance (epi_comp' inferInstance
    (epi_comp' inferInstance (epi_comp' hα (@IsIso.epi_of_iso _ _ _ _ i.hom i.isIso_hom))))
  exact ⟨(SheafOfModules.free.generatingSections (ULift.{w} (Fin n))).ofEpi u,
    ⟨inferInstanceAs (Finite (ULift.{w} (Fin n)))⟩⟩

end AlgebraicGeometry.RingedSite

end
