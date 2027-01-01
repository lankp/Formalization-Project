/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/PseudoCoherent/Representatives.lean,
StacksFrontier/AlgebraicGeometry/PseudoCoherentSites/BoundedAboveGeneral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; a proof through approximations;
statements on the degree, on vanishing cohomology and on bounds from other files; docstrings.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Preliminaries.CohomologyOnSites.PseudoCoherent.StrictlyPerfectApproximations
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.Truncations

/-!
# Representatives of a pseudo-coherent object

Let `(C, O)` be a ringed site and `E` an `m`-pseudo-coherent object of `D(O)`. Then every complex
that represents `E` is `m`-pseudo-coherent (Tag 08FU, part (2)). So `E` is pseudo-coherent if and
only if it is `m`-pseudo-coherent for all `m`, and objects without cohomology in the degrees `≥ m`
are `m`-pseudo-coherent.

## Main results

* `AlgebraicGeometry.RingedSite.isPseudoCoherentComplexFrom_of_iso`: a complex that represents an
  `m`-pseudo-coherent object is `m`-pseudo-coherent ([Stacks, Tag 08FU], part (2)).
* `AlgebraicGeometry.RingedSite.isPseudoCoherentFrom_of_isApproximation`: the target of an
  approximation in the degrees `≥ m` of an `m`-pseudo-coherent object.
* `AlgebraicGeometry.RingedSite.isPseudoCoherent_iff_forall_isPseudoCoherentFrom`
* `AlgebraicGeometry.RingedSite.isPseudoCoherentFrom_of_isLE`: vanishing cohomology.
* `AlgebraicGeometry.RingedSite.exists_local_isZero_homology_gt`: a pseudo-coherent object is
  locally bounded above.

## References

* [Stacks Project, Tag 08FU](https://stacks.math.columbia.edu/tag/08FU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CochainComplex
open DCAG.SheafOfModules.LocalCokernel
open DCAG.SheafOfModules.Tensor (ringSheaf)
open scoped ZeroObject

universe u v w d

/-- The approximations in the derived category: `α` is an approximation in the degrees `≥ m` if and
only if its image has the corresponding properties on the cohomology of the objects of the derived
category. -/
theorem CochainComplex.isApproximation_iff_homologyFunctor_map {A : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory A] {K L : CochainComplex A ℤ} (α : K ⟶ L) (m : ℤ) :
    IsApproximation α m ↔
      (∀ j, m < j → IsIso ((DerivedCategory.homologyFunctor A j).map (DerivedCategory.Q.map α))) ∧
        Epi ((DerivedCategory.homologyFunctor A m).map (DerivedCategory.Q.map α)) :=
  and_congr (forall₂_congr fun j _ ↦
      (NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors A j) α).symm)
    (NatIso.epi_map_iff (DerivedCategory.homologyFunctorFactors A m) α).symm

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, v, w})
  [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{w}]
  [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

attribute [local instance] ovFunctorLimits ovFunctorColimits overMapLimits overMapColimits
  iterHasSheafify iterWEq iterHasSheafifyAll iterWEqAll

/-! ### Complexes -/

section Complexes

variable {K L Y : CochainComplex (SheafOfModules.{w} (ringSheaf X.O)) ℤ} {m : ℤ}

variable [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

variable {X} in
/-- Let `K ⟶ L` be an isomorphism on cohomology in the degrees `> m` and an epimorphism in the
degree `m`. If `K` is `m`-pseudo-coherent, then so is `L`. -/
theorem isPseudoCoherentComplexFrom_of_isApproximation (h : X.IsPseudoCoherentComplexFrom K m)
    (f : K ⟶ L) (hf : IsApproximation f m) : X.IsPseudoCoherentComplexFrom L m := fun U ↦
  let ⟨S, hS, h⟩ := h U
  ⟨S, hS, fun V g hg ↦ let ⟨P, hP, _, hα⟩ := h g hg
    ⟨P, hP, _, IsApproximation.comp hα (hf.map (SheafOfModules.overFunctor.{w} (ringSheaf X.O) V))⟩⟩

/-- A strictly perfect complex is `m`-pseudo-coherent for every `m`. -/
theorem isPseudoCoherentComplexFrom_of_isStrictlyPerfect (hK : IsStrictlyPerfect (ringSheaf X.O) K)
    (m : ℤ) : X.IsPseudoCoherentComplexFrom K m := fun _ ↦
  ⟨⊤, by simp, fun V _ _ ↦ ⟨_, SheafOfModules.isStrictlyPerfect_map
    (SheafOfModules.overFunctor.{w} (ringSheaf X.O) V)
    (DCAG.SheafOfModules.overFunctorUnitIso (ringSheaf X.O) V).symm hK, 𝟙 _,
    isApproximation_of_quasiIso _ m⟩⟩

variable {X} in
/-- Let `K ⟶ Y ⟵ L` be quasi-isomorphisms.  If `K|_U` has a strictly perfect approximation, then the
objects over `U` over which `L` has one cover `U`. -/
theorem approximationSieve_mem_of_quasiIso {U : X.C} (h : X.HasStrictlyPerfectApproximation K m U)
    (f : K ⟶ Y) (s : L ⟶ Y) [QuasiIso f] [QuasiIso s] : X.approximationSieve L m U ∈ X.J U := by
  obtain ⟨P, hP, α, hα⟩ := h
  let F := SheafOfModules.overFunctor.{w} (ringSheaf X.O) U
  obtain ⟨a, _, ha⟩ := hP.exists_isZero_X
  obtain ⟨S, hS, h⟩ := SheafOfModules.exists_coveringSieve_lift_homotopy hP a
    (fun j hj ↦ ha j (.inl hj)) ((F.mapHomologicalComplex _).map s)
    (isApproximation_of_quasiIso _ a) (α ≫ (F.mapHomologicalComplex _).map f)
  refine X.J.superset_covering (fun V g hg ↦ ?_) hS
  obtain ⟨β, ⟨H⟩⟩ := h g hg
  let G := SheafOfModules.overMap.{w} (ringSheaf X.O) g
  exact X.hasStrictlyPerfectApproximation_of_overMap g
    (SheafOfModules.isStrictlyPerfect_overMap _ g hP)
    β (((hα.comp_quasiIso ((F.mapHomologicalComplex _).map f)).map G).of_homotopy H.symm).of_comp

end Complexes

/-! ### Objects of the derived category -/

section Derived

variable [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasDerivedCategory.{d} (SheafOfModules.{w} (ringSheaf X.O))]
  (E : DerivedCategory (SheafOfModules.{w} (ringSheaf X.O))) (m : ℤ)

/-- **Tag 08FU, part (2).**  A complex that represents an `m`-pseudo-coherent object of `D(O)` is
`m`-pseudo-coherent. -/
@[stacks 08FU "part (2)"]
theorem isPseudoCoherentComplexFrom_of_iso (hE : X.IsPseudoCoherentFrom E m)
    (K : CochainComplex (SheafOfModules.{w} (ringSheaf X.O)) ℤ) (e : DerivedCategory.Q.obj K ≅ E) :
    X.IsPseudoCoherentComplexFrom K m := by
  obtain ⟨L, hL, ⟨e'⟩⟩ := hE
  obtain ⟨Y, f, s, _, hfs⟩ := DerivedCategory.left_fac (e' ≪≫ e.symm).hom
  have : QuasiIso s := (DerivedCategory.isIso_Q_map_iff_quasiIso _ s).1 inferInstance
  have : QuasiIso f := by
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, ← (IsIso.eq_comp_inv _).1 hfs]
    infer_instance
  refine (X.isPseudoCoherentComplexFrom_iff_approximationSieve_mem K m).2 fun U ↦ ?_
  obtain ⟨S, hS, h⟩ := hL U
  refine X.approximationSieve_mem_of_locally K m _ hS fun V g ⟨W, a, b, hb, _⟩ ↦ ?_
  exact X.pullback_approximationSieve K m a ▸
    X.J.pullback_stable a (approximationSieve_mem_of_quasiIso (h b hb) f s)

variable {E} in
/-- An object of `D(O)` is `m`-pseudo-coherent if and only if a given complex that represents it is.
-/
theorem isPseudoCoherentFrom_iff_isPseudoCoherentComplexFrom
    {K : CochainComplex (SheafOfModules.{w} (ringSheaf X.O)) ℤ} (e : DerivedCategory.Q.obj K ≅ E) :
    X.IsPseudoCoherentFrom E m ↔ X.IsPseudoCoherentComplexFrom K m :=
  ⟨fun h ↦ X.isPseudoCoherentComplexFrom_of_iso E m h K e, fun h ↦ ⟨K, h, ⟨e⟩⟩⟩

variable {E} in
/-- An object isomorphic to an `m`-pseudo-coherent one is `m`-pseudo-coherent. -/
theorem isPseudoCoherentFrom_of_iso {F : DerivedCategory (SheafOfModules.{w} (ringSheaf X.O))}
    (hE : X.IsPseudoCoherentFrom E m) (e : F ≅ E) : X.IsPseudoCoherentFrom F m :=
  let ⟨K, hK, ⟨e'⟩⟩ := hE
  ⟨K, hK, ⟨e' ≪≫ e.symm⟩⟩

variable {m} in
/-- An `m`-pseudo-coherent object is `n`-pseudo-coherent for `n ≥ m`. -/
theorem isPseudoCoherentFrom_mono {n : ℤ} (hE : X.IsPseudoCoherentFrom E m) (hn : m ≤ n) :
    X.IsPseudoCoherentFrom E n :=
  let ⟨K, hK, e⟩ := hE
  ⟨K, X.isPseudoCoherentComplexFrom_mono K hK hn, e⟩

/-- An object of `D(O)` is pseudo-coherent if and only if it is `m`-pseudo-coherent for all `m`. -/
theorem isPseudoCoherent_iff_forall_isPseudoCoherentFrom :
    X.IsPseudoCoherent E ↔ ∀ m, X.IsPseudoCoherentFrom E m :=
  ⟨fun ⟨K, hK, e⟩ m ↦ ⟨K, hK m, e⟩, fun h ↦ ⟨_, fun m ↦ X.isPseudoCoherentComplexFrom_of_iso E m
      (h m) _
    (DerivedCategory.Q.objObjPreimageIso E), ⟨DerivedCategory.Q.objObjPreimageIso E⟩⟩⟩

/-- The object of `D(O)` that a strictly perfect complex represents is `m`-pseudo-coherent for every
`m`. -/
theorem isPseudoCoherentFrom_Q_of_isStrictlyPerfect
    (P : CochainComplex (SheafOfModules.{w} (ringSheaf X.O)) ℤ)
    (hP : IsStrictlyPerfect (ringSheaf X.O) P) (m : ℤ) : X.IsPseudoCoherentFrom
      (DerivedCategory.Q.obj P) m :=
  ⟨P, X.isPseudoCoherentComplexFrom_of_isStrictlyPerfect hP m, ⟨Iso.refl _⟩⟩

variable {E m} in
/-- Let `E ⟶ F` be a morphism of `D(O)` that is an isomorphism on cohomology in the degrees `> m`
and an epimorphism in the degree `m`. If `E` is `m`-pseudo-coherent, then so is `F`. -/
theorem isPseudoCoherentFrom_of_isApproximation
    {F : DerivedCategory (SheafOfModules.{w} (ringSheaf X.O))} (hE : X.IsPseudoCoherentFrom E m)
    (f : E ⟶ F) (hf : ∀ i, m < i → IsIso ((DerivedCategory.homologyFunctor _ i).map f))
    (hm : Epi ((DerivedCategory.homologyFunctor _ m).map f)) : X.IsPseudoCoherentFrom F m := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hE
  let e' := DerivedCategory.Q.objObjPreimageIso F
  obtain ⟨Y, g, s, _, hgs⟩ := DerivedCategory.left_fac (e.hom ≫ f ≫ e'.inv)
  have hg := ((IsIso.eq_comp_inv _).1 hgs).symm
  refine ⟨Y, isPseudoCoherentComplexFrom_of_isApproximation hK g ?_,
    ⟨(asIso (DerivedCategory.Q.map s)).symm ≪≫ e'⟩⟩
  refine (isApproximation_iff_homologyFunctor_map g m).2 ⟨fun i hi ↦ ?_, ?_⟩
  · have := hf i hi
    simp only [hg, Functor.map_comp]
    infer_instance
  · simp only [hg, Functor.map_comp]
    infer_instance

/-- An object of `D(O)` without cohomology in the degrees `> n` is `(n + 1)`-pseudo-coherent. -/
theorem isPseudoCoherentFrom_of_isLE (n : ℤ) [E.IsLE n] : X.IsPseudoCoherentFrom E (n + 1) := by
  have h (i : ℤ) (hi : n < i) := DerivedCategory.isZero_of_isLE E n i hi
  have h0 (i : ℤ) := Functor.map_isZero (DerivedCategory.homologyFunctor
    (SheafOfModules.{w} (ringSheaf X.O)) i) (Functor.map_isZero DerivedCategory.Q (isZero_zero _))
  refine X.isPseudoCoherentFrom_of_isApproximation (X.isPseudoCoherentFrom_Q_of_isStrictlyPerfect
    0 (isStrictlyPerfect_of_isZero_X fun i ↦ (HomologicalComplex.eval _ _ i).map_isZero
      (isZero_zero _)) (n + 1)) 0 (fun i hi ↦ (h0 i).isIso (h i (by lia)) _)
        ((h (n + 1) (by lia)).epi _)

/-- A zero object of `D(O)` is `m`-pseudo-coherent for every `m`. -/
theorem isPseudoCoherentFrom_of_isZero (hE : IsZero E) : X.IsPseudoCoherentFrom E m := by
  have : E.IsLE (m - 1) := (DerivedCategory.isLE_iff E _).2 fun i _ ↦ Functor.map_isZero _ hE
  simpa using X.isPseudoCoherentFrom_of_isLE E (m - 1)

/-- A zero object of `D(O)` is pseudo-coherent. -/
theorem isPseudoCoherent_of_isZero (hE : IsZero E) : X.IsPseudoCoherent E :=
  (X.isPseudoCoherent_iff_forall_isPseudoCoherentFrom E).2 fun m ↦
    X.isPseudoCoherentFrom_of_isZero E m hE

variable {E m} in
/-- An `m`-pseudo-coherent object `E` of `D(O)` is locally bounded above: every object `U` has a
covering by objects `V` such that `H^j(E)|_V = 0` for all large `j`. -/
theorem exists_local_isZero_homology_gt (hE : X.IsPseudoCoherentFrom E m) (U : X.C) :
    ∃ S : Presieve U, Sieve.generate S ∈ X.J U ∧ ∀ ⦃V : X.C⦄ (f : V ⟶ U), S f → ∃ b : ℤ, ∀ j : ℤ,
      b < j → IsZero (((DerivedCategory.homologyFunctor
        (SheafOfModules.{w} (ringSheaf X.O)) j).obj E).over V) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hE
  obtain ⟨S, hS, h⟩ := hK U
  refine ⟨S, hS, fun V f hf ↦ ?_⟩
  obtain ⟨P, hP, α, hα, -⟩ := h f hf
  obtain ⟨_, b, hb⟩ := hP.exists_isZero_X
  refine ⟨max b m, fun j hj ↦ ?_⟩
  have := hα j (by lia)
  let F := SheafOfModules.overFunctor.{w} (ringSheaf X.O) V
  have h : IsZero ((X.restrictComplex K V).homology j) :=
    (ShortComplex.isZero_homology_of_isZero_X₂ (P.sc j) (hb j (.inr (by lia)))).of_iso
      (asIso (HomologicalComplex.homologyMap α j)).symm
  exact (h.of_iso ((K.sc j).mapHomologyIso F).symm).of_iso (F.mapIso
    ((DerivedCategory.homologyFunctor _ j).mapIso e.symm ≪≫
      (DerivedCategory.homologyFunctorFactors _ j).app K))

end Derived

end AlgebraicGeometry.RingedSite

end
