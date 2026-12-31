/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/FinitePresentationOnSiteUniverses.lean
StacksFrontier/AlgebraicGeometry/Topologies/FinitePresentationOnSiteOfFinitePresentation.lean
StacksFrontier/AlgebraicGeometry/Topologies/FinitePresentationOnSitePullbackModules.lean
StacksFrontier/AlgebraicGeometry/Topologies/FinitePresentationOnSiteOfIsFinitePresentation.lean
StacksFrontier/AlgebraicGeometry/Topologies/FinitePresentationQuasicoherentOnSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SheavesOfModules.Divisors.IdealSheafSections.DualBasisOne
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import Preliminaries.CohomologyOnSites.DerivedPushforward.AdditivityOfDirectAndInverseImage
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackGlobalPresentation
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackPresentationAssembly
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSiteOfPresentation
public import SchemeTheory.TopologiesOnSchemes.FinitePresentationFromCoherence
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Two definitions of finite presentation on a site

A sheaf of modules `M` on a site is of finite presentation if every object has a covering on whose
members `M` is the cokernel of a map between finite sums of copies of the structure sheaf
(`SheafOfModules.IsFinitePresentationOnSite`).  Mathlib's `SheafOfModules.IsFinitePresentation` asks
for finite presentations by free modules on the members of one covering of the final object.
The two agree, in every universe of the sections.

## Main results

* `SheafOfModules.hasFiniteGlobalPresentation_iff`: `M` has a finite global presentation if and only
  if it has a finite presentation by free modules.
* `SheafOfModules.isFinitePresentationOnSite_iff`: the two definitions agree.
* `DCAG.SheafOfModules.isQuasicoherentOnSite_of_isFinitePresentation`: a module of finite
  presentation is quasi-coherent.
* `DCAG.Sheaves.FinitePresentation.pullbackModules_isFinitePresentationOnSite`: the pullback along a
  morphism of ringed topoi preserves finite presentation.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 03DO](https://stacks.math.columbia.edu/tag/03DO)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v m

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {S : Sheaf J RingCat.{m}}

section Global

variable [HasWeakSheafify J AddCommGrpCat.{m}] [J.WEqualsLocallyBijective AddCommGrpCat.{m}]

/-- A functor which preserves colimits maps the free module on `I` to a coproduct indexed by any
`γ ≃ I`. -/
private theorem nonempty_isColimit_map_freeCofan_of_equiv {D : Type*} [Category D]
    (U : SheafOfModules.{m} S ⥤ D)
    [PreservesColimitsOfSize.{m, m} U] {γ : Type*} (I : Type m) (q : γ ≃ I) :
    Nonempty (IsColimit (Cofan.mk (f := fun _ : γ ↦ U.obj (unit S)) (U.obj (free I))
      fun i ↦ U.map ((freeCofan I).inj (q i)))) :=
  ⟨(IsColimit.whiskerEquivalenceEquiv (Discrete.equivalence q)
    ((Cofan.isColimitMapCoconeEquiv U _ (freeCofan I))
      (isColimitOfPreserves U (isColimitFreeCofan I)))).ofIsoColimit
        (Cocone.ext (Iso.refl _) fun _ ↦ Category.comp_id _)⟩

/-- Let `U` be a fully faithful functor which preserves colimits, and let `U M` be the cokernel of a
map from a sum of `k` to a sum of `n` copies of the image of the structure sheaf. Then `M` has a
finite presentation by free modules. -/
private theorem exists_presentation_isFinite_of_isColimit_cokernelCofork {D : Type*} [Category D]
    [HasZeroMorphisms D] (U : SheafOfModules.{m} S ⥤ D) [PreservesColimitsOfSize.{m, m} U]
    [U.PreservesZeroMorphisms] [U.Full] [U.Faithful] {M : SheafOfModules.{m} S} {n k : ℕ} {P Q : D}
    {ι : ∀ _ : Fin n, U.obj (unit S) ⟶ P} {κ : ∀ _ : Fin k, U.obj (unit S) ⟶ Q}
    (hP : IsColimit (Cofan.mk P ι)) (hQ : IsColimit (Cofan.mk Q κ)) (a : Q ⟶ P) (b : P ⟶ U.obj M)
    (hab : a ≫ b = 0) (hcok : IsColimit (CokernelCofork.ofπ b hab)) :
    ∃ p : M.Presentation, p.IsFinite := by
  let : HasSheafify J AddCommGrpCat.{m} :=
    AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  obtain ⟨hP'⟩ :=
    nonempty_isColimit_map_freeCofan_of_equiv U (ULift.{m} (Fin n)) Equiv.ulift.symm
  obtain ⟨hQ'⟩ :=
    nonempty_isColimit_map_freeCofan_of_equiv U (ULift.{m} (Fin k)) Equiv.ulift.symm
  let eP : P ≅ U.obj (free (ULift.{m} (Fin n))) := hP.coconePointUniqueUpToIso hP'
  let eQ : Q ≅ U.obj (free (ULift.{m} (Fin k))) := hQ.coconePointUniqueUpToIso hQ'
  obtain ⟨b₀, hb₀⟩ := U.map_surjective (eP.inv ≫ b)
  obtain ⟨a₀, ha₀⟩ := U.map_surjective (eQ.inv ≫ a ≫ eP.hom)
  have h₁ : (eQ.inv ≫ a ≫ eP.hom) ≫ eP.inv ≫ b = 0 := by simp [hab]
  have h₀ : a₀ ≫ b₀ = 0 :=
    U.map_injective (by rw [U.map_comp, ha₀, hb₀]; exact h₁.trans (U.map_zero _ _).symm)
  let e : parallelPair a 0 ≅ parallelPair (U.map a₀) 0 :=
    parallelPair.ext eQ eP (by simp [ha₀]) (by simp)
  have h : IsColimit ((CokernelCofork.ofπ b₀ h₀).map U) :=
    IsColimit.equivOfNatIsoOfIso e (CokernelCofork.ofπ b hab) ((CokernelCofork.ofπ b₀ h₀).map U)
      (Cofork.ext (Iso.refl _) ((Category.comp_id _).trans hb₀.symm)) hcok
  exact ⟨presentationOfIsCokernelFree a₀ b₀ h₀
      (isColimitOfReflects U ((CokernelCofork.isColimitMapCoconeEquiv _ U).symm h)),
    ⟨⟨Finite.of_equiv (Fin n) Equiv.ulift.symm⟩, ⟨Finite.of_equiv (Fin k) Equiv.ulift.symm⟩⟩⟩

/-- A sheaf of modules is the cokernel of a map between finite sums of copies of the structure
sheaf if and only if it has a finite presentation by free modules. -/
theorem hasFiniteGlobalPresentation_iff {M : SheafOfModules.{m} S} :
    M.HasFiniteGlobalPresentation ↔ ∃ p : M.Presentation, p.IsFinite := by
  let : HasSheafify J AddCommGrpCat.{m} :=
    AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  let : HasSheafify J AddCommGrpCat.{max u v m} :=
    GrothendieckTopology.hasSheafify_addCommGrpCat.{max u v m, v, u} J
  let : J.WEqualsLocallyBijective AddCommGrpCat.{max u v m} :=
    AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_addCommGrpCat.{max u v m, u, v} J
  let U := uliftForPresentationFunctor.{u, v, m, m, max u v m} (R := S)
  have hU : PreservesColimitsOfSize.{m, m} U :=
    uliftForPresentationFunctor_preservesColimits.{u, v, m, m, max u v m} (R := S)
  have : PreservesColimitsOfSize.{0, 0} U := preservesColimitsOfSize_shrink U
  have : U.PreservesZeroMorphisms :=
    preservesZeroMorphisms_uliftForPresentationFunctor.{u, v, m, m, max u v m} (R := S)
  have : U.Full := full_uliftForPresentationFunctor S
  have : U.Faithful := faithful_uliftForPresentationFunctor S
  refine ⟨?_, ?_⟩
  · rintro ⟨n, k, P, Q, ι, κ, ⟨hP⟩, ⟨hQ⟩, a, b, hab, ⟨hcok⟩⟩
    exact exists_presentation_isFinite_of_isColimit_cokernelCofork U hP hQ a b hab hcok
  · rintro ⟨p, hp⟩
    have := hp.isFiniteType_generators.finite
    have := hp.isFiniteType_relations.finite
    obtain ⟨n, ⟨eg⟩⟩ := Finite.exists_equiv_fin p.generators.I
    obtain ⟨k, ⟨er⟩⟩ := Finite.exists_equiv_fin p.relations.I
    exact ⟨n, k, _, _, _, _, nonempty_isColimit_map_freeCofan_of_equiv U _ eg.symm,
      nonempty_isColimit_map_freeCofan_of_equiv U _ er.symm, _, _, _,
      ⟨isColimitCoforkMapOfIsColimit' U _ p.isColimit⟩⟩

/-- A module with a finite presentation by free modules has a finite global presentation. -/
theorem HasFiniteGlobalPresentation.of_presentation {M : SheafOfModules.{m} S}
    (p : M.Presentation) (hp : p.IsFinite) : M.HasFiniteGlobalPresentation :=
  hasFiniteGlobalPresentation_iff.2 ⟨p, hp⟩

end Global

variable [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{m}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{m}]

/-- A module of finite presentation on the site is of finite presentation in Mathlib's sense. -/
theorem isFinitePresentation_of_isFinitePresentationOnSite (M : SheafOfModules.{m} S)
    (hM : M.IsFinitePresentationOnSite) : M.IsFinitePresentation := by
  rw [DCAG.SheafOfModules.isFinitePresentation_iff_exists_cover_finite_presentations]
  refine ⟨{V : C | (M.over V).HasFiniteGlobalPresentation}, fun i ↦ i.1, fun W ↦ ?_,
    fun i ↦ hasFiniteGlobalPresentation_iff.1 i.2⟩
  obtain ⟨I, V, f, hV, hp⟩ := hM.locally_hasFiniteGlobalPresentation W
  refine J.superset_covering ((Sieve.ofArrows_le_ofObjects V f).trans (Sieve.ofObjects_mono ?_)) hV
  rintro x ⟨i, rfl⟩
  exact ⟨⟨V i, hp i⟩, rfl⟩

/-- A module of finite presentation in Mathlib's sense is of finite presentation on the site. -/
theorem isFinitePresentationOnSite_of_isFinitePresentation (M : SheafOfModules.{m} S)
    [h : M.IsFinitePresentation] : M.IsFinitePresentationOnSite := by
  obtain ⟨σ, hσ⟩ := h.exists_quasicoherentData
  refine ⟨fun W ↦ ⟨{g : Over W // (Sieve.ofObjects σ.X W) g.hom}, fun a ↦ a.1.left, fun a ↦ a.1.hom,
    J.superset_covering (fun X g hg ↦ ?_) (σ.coversTop W), fun a ↦ ?_⟩⟩
  · exact (Sieve.mem_ofArrows_iff _ _ _).2 ⟨⟨Over.mk g, hg⟩, 𝟙 X, by simp⟩
  · obtain ⟨k, ⟨b⟩⟩ := (Sieve.mem_ofObjects_iff σ.X a.1.hom).1 a.2
    exact DCAG.SheafOfModules.FinitePresentationTransport.hasFiniteGlobalPresentation_overMap
      M b (.of_presentation (σ.presentation k) inferInstance)

/-- The two definitions of finite presentation agree. -/
theorem isFinitePresentationOnSite_iff (M : SheafOfModules.{m} S) :
    M.IsFinitePresentationOnSite ↔ M.IsFinitePresentation :=
  ⟨isFinitePresentation_of_isFinitePresentationOnSite M,
    fun _ ↦ isFinitePresentationOnSite_of_isFinitePresentation M⟩

end SheafOfModules

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{m}}

/-- A sheaf of modules of finite presentation is quasi-coherent. -/
@[ega "0 5.2.5" "more general"]
theorem isQuasicoherentOnSite_of_isFinitePresentation
    [∀ W : C, HasWeakSheafify (J.over W) AddCommGrpCat.{m}]
    [∀ W : C, (J.over W).WEqualsLocallyBijective AddCommGrpCat.{m}]
    (M : _root_.SheafOfModules.{m} R) [M.IsFinitePresentation] :
    M.IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_of_quasicoherentData
    (_root_.SheafOfModules.IsFinitePresentation.exists_quasicoherentData M).choose

end DCAG.SheafOfModules

namespace DCAG.Sheaves.FinitePresentation

open AlgebraicGeometry DCAG.Sheaves.RingedToposModules

universe v' u' w

/-- The pullback along a morphism of ringed topoi preserves finite presentation. -/
theorem pullbackModules_isFinitePresentationOnSite
    {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w}}
    [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [X.J.HasSheafCompose (forget RingCat.{w})]
    [Y.J.HasSheafCompose (forget RingCat.{w})]
    [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
    [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})]
    [HasWeakSheafify X.J AddCommGrpCat.{w}] [HasWeakSheafify Y.J AddCommGrpCat.{w}]
    [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ Z : X.C, HasWeakSheafify (X.J.over Z) AddCommGrpCat.{w}]
    [∀ Z : Y.C, HasWeakSheafify (Y.J.over Z) AddCommGrpCat.{w}]
    [∀ Z : X.C, (X.J.over Z).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ Z : Y.C, (Y.J.over Z).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (f : RingedToposHom X Y) (F : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
    (hF : F.IsFinitePresentationOnSite) :
    ((f.pullbackModules).obj F).IsFinitePresentationOnSite :=
  have := SheafOfModules.isFinitePresentation_of_isFinitePresentationOnSite F hF
  have := isFinitePresentation_pullbackModules f F
  SheafOfModules.isFinitePresentationOnSite_of_isFinitePresentation _

end DCAG.Sheaves.FinitePresentation

end
