/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/StrictlyHenselianVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Preliminaries.CommutativeAlgebra.Etale.ResidueFieldExtension
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.QuasiFinite
public import Preliminaries.MoreOnAlgebra.Variety.CompleteLocal.StrictlyHenselian
public import SchemeTheory.EtaleCohomology.GaloisActionStalks.Basic
public import SchemeTheory.EtaleCohomology.GeometricPointFiber
public import SchemeTheory.TopologiesOnSchemes.Etale.Limits
public import SchemeTheory.TopologiesOnSchemes.Etale.SiteAxioms
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import SchemeTheory.EtaleCohomology.PullbackStalk.SitePoint

/-!
# Global sections of étale sheaves over a strictly henselian local ring

## Main results

* `DCAG.StrictlyHenselian.globalSections_preservesFiniteColimits`: the functor of global sections on
  étale sheaves of abelian groups over the spectrum of a strictly henselian local ring is exact.

## References

* [Stacks Project, Tag 03QO](https://stacks.math.columbia.edu/tag/03QO)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u w

namespace DCAG.StrictlyHenselian

/-- Let `R` be a strictly henselian local ring, `A` an étale `R`-algebra and `α : A ⟶ Ω` a
homomorphism to a field that is local on `R`. Then there is a retraction `σ : A ⟶ R` with `α(a) =
α(σ(a))`. -/
private theorem exists_residue_compatible_retraction
    {R A : Type u} {Ω : Type w} [CommRing R] [CommRing A] [Field Ω] [Algebra R A]
    [HenselianLocalRing R] [Algebra.Etale R A]
    [IsSepClosed (IsLocalRing.ResidueField R)]
    (α : A →+* Ω) (β : R →+* Ω) (hα : α.comp (algebraMap R A) = β)
    (hβ : RingHom.ker β = IsLocalRing.maximalIdeal R) :
    ∃ σ : A →ₐ[R] R, ∀ a, a - algebraMap R A (σ a) ∈ RingHom.ker α := by
  let P : Ideal A := RingHom.ker α
  let : P.IsPrime := RingHom.ker_isPrime α
  have hlo : P.comap (algebraMap R A) = IsLocalRing.maximalIdeal R := by
    change RingHom.ker (α.comp (algebraMap R A)) = _
    rw [hα, hβ]
  let hP : P.LiesOver (IsLocalRing.maximalIdeal R) := ⟨hlo.symm⟩
  let := hP
  have hres : Function.Bijective
      ⇑(Ideal.ResidueField.mapₐ (IsLocalRing.maximalIdeal R) P (Algebra.ofId R A)
        Ideal.LiesOver.over) := by
    let : Algebra (Localization.AtPrime (IsLocalRing.maximalIdeal R)) (Localization.AtPrime P) :=
      Localization.AtPrime.algebraOfLiesOver _ _
    let : IsScalarTower R (Localization.AtPrime (IsLocalRing.maximalIdeal R))
        (Localization.AtPrime P) := inferInstance
    have hfin := Algebra.IsEtaleAt.map_eq_maximalIdeal_and_finite_isSeparable_residueField
      (IsLocalRing.maximalIdeal R) P
    let : Algebra.IsSeparable (IsLocalRing.maximalIdeal R).ResidueField P.ResidueField :=
      hfin.2.2
    let e : (IsLocalRing.ResidueField R) ≃+*
        (IsLocalRing.maximalIdeal R).ResidueField :=
      RingEquiv.ofBijective (algebraMap (R ⧸ IsLocalRing.maximalIdeal R)
        (IsLocalRing.maximalIdeal R).ResidueField)
        (IsLocalRing.maximalIdeal R).bijective_algebraMap_quotient_residueField
    let : IsSepClosed (IsLocalRing.maximalIdeal R).ResidueField := IsSepClosed.of_ringEquiv e.symm
    change Function.Bijective
      (algebraMap (IsLocalRing.maximalIdeal R).ResidueField P.ResidueField)
    exact IsSepClosed.algebraMap_bijective _ _
  exact henselian_etale_residue_point_section R A P hres

/-- Two sections of an étale morphism to the spectrum of a local ring are equal if they agree at a
geometric point over the closed point. -/
private theorem etale_section_unique
    {R : Type u} [CommRing R] [IsLocalRing R]
    (s : GeometricPoint (Spec (.of R)))
    (hs : s.LiesOver (IsLocalRing.closedPoint R))
    (T : Scheme.{u}) (g : T ⟶ Spec (.of R)) [Etale g]
    (t₁ t₂ : Spec (.of R) ⟶ T)
    (h₁ : t₁ ≫ g = 𝟙 _) (h₂ : t₂ ≫ g = 𝟙 _)
    (hp : s.hom ≫ t₁ = s.hom ≫ t₂) : t₁ = t₂ := by
  let d := pullback.diagonal g
  let w := pullback.lift t₁ t₂ (by rw [h₁, h₂])
  have hsp : s.hom ≫ w = s.hom ≫ t₁ ≫ d := by
    apply pullback.hom_ext
    · simp [w, d]
    · simp [w, d, hp]
  have hclosed : IsLocalRing.closedPoint R ∈ w ⁻¹ᵁ d.opensRange := by
    refine ⟨t₁ (IsLocalRing.closedPoint R), ?_⟩
    have h := congrArg (fun f : s.source ⟶ pullback g g ↦ f default) hsp
    change w (s.hom default) = d (t₁ (s.hom default)) at h
    rw [hs] at h
    exact h.symm
  have htop : w ⁻¹ᵁ d.opensRange = ⊤ := IsLocalRing.closed_point_mem_iff.mp hclosed
  have hl : IsOpenImmersion.lift d w (by
      rintro _ ⟨x, rfl⟩
      exact (htop.symm ▸ trivial : x ∈ w ⁻¹ᵁ d.opensRange)) ≫ d = w :=
    IsOpenImmersion.lift_fac _ _ _
  calc
    t₁ = w ≫ pullback.fst g g := (pullback.lift_fst _ _ _).symm
    _ = w ≫ pullback.snd g g := by rw [← hl]; simp [d]
    _ = t₂ := pullback.lift_snd _ _ _

/-- The kernel of `R ⟶ K` for a geometric point `Spec K ⟶ Spec R` over the closed point is the
maximal ideal. -/
private theorem ker_of_liesOver_closedPoint {R : Type u} [CommRing R] [IsLocalRing R]
    (s : GeometricPoint (Spec (.of R))) (hs : s.LiesOver (IsLocalRing.closedPoint R))
    (β : CommRingCat.of R ⟶ .of s.residueField) (hβ : Spec.map β = s.hom) :
    RingHom.ker β.hom = IsLocalRing.maximalIdeal R := by
  have hp : Spec.map β (default : Spec (.of s.residueField)) = IsLocalRing.closedPoint R := hβ ▸ hs
  rw [RingHom.ker_eq_comap_bot]
  change (Spec.map β (default : Spec (.of s.residueField))).asIdeal = _
  simpa [IsLocalRing.closedPoint] using congrArg PrimeSpectrum.asIdeal hp

/-- A lift of a geometric point over the closed point of a strictly henselian local ring to an étale
scheme extends to a section. -/
theorem exists_etale_section
    {R : Type u} [CommRing R] [HenselianLocalRing R]
    [IsSepClosed (IsLocalRing.ResidueField R)]
    (s : GeometricPoint (Spec (.of R)))
    (hs : s.LiesOver (IsLocalRing.closedPoint R))
    (T : Scheme.{u}) (g : T ⟶ Spec (.of R)) [Etale g]
    (x : s.source ⟶ T) (hx : x ≫ g = s.hom) :
    ∃ t : Spec (.of R) ⟶ T, t ≫ g = 𝟙 _ ∧ s.hom ≫ t = x := by
  obtain ⟨β, hβ⟩ := Spec.map_surjective s.hom
  obtain ⟨A, i, _, g', q, hg', hq, hqg⟩ := Scheme.exists_affine_factorization
    (𝟙 (Spec (.of R))) g x s.hom ((Category.comp_id _).trans hx.symm)
  rw [Category.comp_id] at hg'
  have : Etale g' := hg' ▸ inferInstance
  let : Algebra R A := (Spec.preimage g').hom.toAlgebra
  have : Algebra.Etale R A := RingHom.Etale.toAlgebra
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mp ((Spec.map_preimage g').symm ▸ inferInstance))
  let α : A →+* s.residueField := (Spec.preimage q).hom
  have hα : α.comp (algebraMap R A) = β.hom := congrArg CommRingCat.Hom.hom
    (Spec.map_injective (by rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, hqg, hβ]) :
      Spec.preimage g' ≫ Spec.preimage q = β)
  obtain ⟨σ, hσ⟩ := exists_residue_compatible_retraction α β.hom hα
    (ker_of_liesOver_closedPoint s hs β hβ)
  let t : Spec (.of R) ⟶ Spec A := Spec.map (CommRingCat.ofHom σ.toRingHom)
  have h₁ : t ≫ g' = 𝟙 _ := by
    rw [← Spec.map_preimage g', ← Spec.map_comp, ← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext σ.commutes))
  have h₂ : s.hom ≫ t = q := by
    rw [← hβ, ← Spec.map_preimage q, ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ ?_))
    have h := RingHom.mem_ker.mp (hσ a)
    rw [map_sub, sub_eq_zero] at h
    exact (RingHom.congr_fun hα (σ a)).symm.trans h.symm
  exact ⟨t ≫ i, by rw [Category.assoc, ← hg', h₁], by rw [← Category.assoc, h₂, hq]⟩

variable (B : BigEtaleSite.{u}) (R : Type u) [CommRing R]
  (hS : B.Contains (Spec (.of R)))
  (s : GeometricPoint (Spec (.of R)))

/-- The final object of the small étale site of `Spec R`, with the geometric point, as an étale
neighbourhood. -/
def finalNeighborhood :
    (geometricPointFiber B (Spec (.of R)) hS s).Elements :=
  Functor.elementsMk _ (SmallEtale.final B (Spec (.of R)) hS)
    ⟨s.hom, by simp [SmallEtale.final]⟩

/-- The morphism from the final object to an étale neighbourhood that the section of
`exists_etale_section` defines. -/
private noncomputable def finalToNeighborhood
    (B : BigEtaleSite.{u}) (R : Type u) [CommRing R]
    (hS : B.Contains (Spec (.of R))) (s : GeometricPoint (Spec (.of R)))
    [StrictlyHenselianLocalRing R]
    (hs : s.LiesOver (IsLocalRing.closedPoint R))
    (U : (geometricPointFiber B (Spec (.of R)) hS s).Elements) :
    finalNeighborhood B R hS s ⟶ U :=
  have : Etale (B.inclusion.map U.1.obj.hom) := U.1.property
  have h := exists_etale_section s hs _ (B.inclusion.map U.1.obj.hom) U.2.1 U.2.2
  etaleNeighborhoodHom B (Spec (.of R)) hS s _ U h.choose
    (h.choose_spec.1.trans (by simp [finalNeighborhood, SmallEtale.final])) h.choose_spec.2

/-- The final object of the small étale site is an initial étale neighbourhood. -/
private noncomputable def finalNeighborhoodIsInitial
    (B : BigEtaleSite.{u}) (R : Type u) [CommRing R]
    (hS : B.Contains (Spec (.of R))) (s : GeometricPoint (Spec (.of R)))
    [StrictlyHenselianLocalRing R]
    (hs : s.LiesOver (IsLocalRing.closedPoint R)) :
    IsInitial (finalNeighborhood B R hS s) := by
  refine IsInitial.ofUniqueHom (fun U ↦ finalToNeighborhood B R hS s hs U) ?_
  intro U m
  let T := (SmallEtale.toScheme B (Spec (.of R)) hS).obj U.1
  let g : T ⟶ Spec (.of R) := B.inclusion.map U.1.obj.hom
  let : Etale g := U.1.property
  let f := finalToNeighborhood B R hS s hs U
  have hbase (k : finalNeighborhood B R hS s ⟶ U) :
      (SmallEtale.toScheme B (Spec (.of R)) hS).map k.hom ≫ g = 𝟙 (Spec (.of R)) := by
    rw [SmallEtale.toScheme_map_comp]
    simp [finalNeighborhood, SmallEtale.final]
  have hmPoint : s.hom ≫
      (SmallEtale.toScheme B (Spec (.of R)) hS).map m.hom = U.2.1 :=
    congrArg Subtype.val m.map_val
  have hfPoint : s.hom ≫
      (SmallEtale.toScheme B (Spec (.of R)) hS).map f.hom = U.2.1 :=
    congrArg Subtype.val f.map_val
  have heq := etale_section_unique s hs T g
    ((SmallEtale.toScheme B (Spec (.of R)) hS).map m.hom)
    ((SmallEtale.toScheme B (Spec (.of R)) hS).map f.hom)
    (hbase m) (hbase f) (by rw [hmPoint, hfPoint])
  apply Functor.Elements.hom_ext
  exact (SmallEtale.toScheme B (Spec (.of R)) hS).map_injective heq

/-- The geometric point over the closed point of a local ring that an algebraic closure of the
residue field defines. -/
private noncomputable def closedGeometricPoint
    (R : Type u) [CommRing R] [IsLocalRing R] :
    GeometricPoint (Spec (.of R)) :=
  ⟨AlgebraicClosure (IsLocalRing.ResidueField R),
    Spec.map (CommRingCat.ofHom
      ((algebraMap (IsLocalRing.ResidueField R)
          (AlgebraicClosure (IsLocalRing.ResidueField R))).comp
        (IsLocalRing.residue R)))⟩

/-- `closedGeometricPoint` lies over the closed point. -/
private theorem closedGeometricPoint_liesOver
    (R : Type u) [CommRing R] [IsLocalRing R] :
    (closedGeometricPoint R).LiesOver (IsLocalRing.closedPoint R) := by
  dsimp only [GeometricPoint.LiesOver, closedGeometricPoint]
  let K := IsLocalRing.ResidueField R
  let Ω := AlgebraicClosure K
  let f : R →+* Ω := (algebraMap K Ω).comp (IsLocalRing.residue R)
  have hf : RingHom.ker f = IsLocalRing.maximalIdeal R := by
    rw [RingHom.ker_comp_of_injective _ (algebraMap K Ω).injective]
    exact IsLocalRing.ker_residue
  change (Spec.map (CommRingCat.ofHom f)) _ = IsLocalRing.closedPoint R
  apply PrimeSpectrum.ext
  rw [Spec.map_apply]
  change Ideal.comap f _ = _
  have hbot : (default : Spec (.of Ω)).asIdeal = ⊥ :=
    @Ideal.eq_bot_of_prime Ω _ _ (default : Spec (.of Ω)).isPrime
  rw [hbot]
  exact hf

/-- For a strictly henselian local ring, the map from the global sections of a sheaf to the stalk at
the closed point is an isomorphism. -/
private theorem isIso_sections_final_comp_colimit_ι
    [StrictlyHenselianLocalRing R] (hs : s.LiesOver (IsLocalRing.closedPoint R))
    {C : Type*} [Category C] [HasWeakSheafify (SmallEtale.topology B (Spec (.of R)) hS) C]
    (F : Sheaf (SmallEtale.topology B (Spec (.of R)) hS) C)
    [HasColimit ((Functor.Elements.π (geometricPointFiber B (Spec (.of R)) hS s)).op ⋙ F.obj)] :
    IsIso ((Sheaf.ΓNatIsoSheafSections (SmallEtale.topology B (Spec (.of R)) hS) C
        (SmallEtale.finalIsTerminal B (Spec (.of R)) hS)).hom.app F ≫
      colimit.ι ((Functor.Elements.π (geometricPointFiber B (Spec (.of R)) hS s)).op ⋙ F.obj)
        (op (finalNeighborhood B R hS s))) := by
  have hΓ : IsIso ((Sheaf.ΓNatIsoSheafSections (SmallEtale.topology B (Spec (.of R)) hS) C
      (SmallEtale.finalIsTerminal B (Spec (.of R)) hS)).hom.app F) := inferInstance
  have hι : IsIso (colimit.ι ((Functor.Elements.π
      (geometricPointFiber B (Spec (.of R)) hS s)).op ⋙ F.obj) (op (finalNeighborhood B R hS s))) :=
    (colimit.isColimit _).isIso_ι_app_of_isTerminal _
      (IsInitial.op _ (finalNeighborhoodIsInitial B R hS s hs))
  exact IsIso.comp_isIso' hΓ hι

/-- The map from the global sections of a sheaf to its stalk at the closed point. -/
private noncomputable def globalSectionsToPointFiber
    (B : BigEtaleSite.{u}) (R : Type u) [CommRing R]
    (hS : B.Contains (Spec (.of R)))
    (s : GeometricPoint (Spec (.of R)))
    [HasSheafify (SmallEtale.topology B (Spec (.of R)) hS)
      AddCommGrpCat.{u + 1}] :
    Sheaf.Γ (SmallEtale.topology B (Spec (.of R)) hS)
      AddCommGrpCat.{u + 1} ⟶
    (geometricPointSitePoint B (Spec (.of R)) hS s).sheafFiber.{u, u, u + 1, u + 1, u + 2}
      (A := AddCommGrpCat.{u + 1}) := by
  let J := SmallEtale.topology B (Spec (.of R)) hS
  let T := SmallEtale.final B (Spec (.of R)) hS
  let I := finalNeighborhood B R hS s
  refine {
    app F := (Sheaf.ΓNatIsoSheafSections J AddCommGrpCat.{u + 1}
      (SmallEtale.finalIsTerminal B (Spec (.of R)) hS)).hom.app F ≫
      colimit.ι ((Functor.Elements.π
        (geometricPointFiber B (Spec (.of R)) hS s)).op ⋙ F.obj)
        (op I)
    naturality := ?_ }
  intro F G f
  let γ := Sheaf.ΓNatIsoSheafSections J AddCommGrpCat.{u + 1}
    (SmallEtale.finalIsTerminal B (Spec (.of R)) hS)
  let Φ := geometricPointSitePoint B (Spec (.of R)) hS s
  have hobj : I.1 = T := by rfl
  let x : Φ.fiber.obj T := hobj ▸ I.2
  change (Sheaf.Γ J AddCommGrpCat.{u + 1}).map f ≫ γ.hom.app G ≫
      Φ.toPresheafFiber T x G.obj =
    γ.hom.app F ≫ Φ.toPresheafFiber T x F.obj ≫ Φ.presheafFiber.map f.hom
  calc
    (Sheaf.Γ J AddCommGrpCat.{u + 1}).map f ≫ γ.hom.app G ≫
        Φ.toPresheafFiber T x G.obj =
        (γ.hom.app F ≫ ((sheafSections J AddCommGrpCat.{u + 1}).obj
          (op T)).map f ≫ Φ.toPresheafFiber T x G.obj) := by
          simp [T]
    _ = γ.hom.app F ≫ Φ.toPresheafFiber T x F.obj ≫
        Φ.presheafFiber.map f.hom := by
          simp [T, sheafSections]

/-- `globalSectionsToPointFiber` is an isomorphism. -/
private theorem isIso_globalSectionsToPointFiber_app
    (B : BigEtaleSite.{u}) (R : Type u) [CommRing R]
    (hS : B.Contains (Spec (.of R)))
    (s : GeometricPoint (Spec (.of R)))
    [StrictlyHenselianLocalRing R]
    (hs : s.LiesOver (IsLocalRing.closedPoint R))
    [HasSheafify (SmallEtale.topology B (Spec (.of R)) hS)
      AddCommGrpCat.{u + 1}]
    (F : Sheaf (SmallEtale.topology B (Spec (.of R)) hS)
      AddCommGrpCat.{u + 1}) :
    IsIso ((globalSectionsToPointFiber B R hS s).app F) := by
  exact isIso_sections_final_comp_colimit_ι B R hS s hs F

/-- The global sections of a sheaf are its stalk at the closed point. -/
private noncomputable def globalSectionsIsoPointFiber
    (B : BigEtaleSite.{u}) (R : Type u) [CommRing R]
    (hS : B.Contains (Spec (.of R)))
    (s : GeometricPoint (Spec (.of R)))
    [StrictlyHenselianLocalRing R]
    (hs : s.LiesOver (IsLocalRing.closedPoint R))
    [HasSheafify (SmallEtale.topology B (Spec (.of R)) hS)
      AddCommGrpCat.{u + 1}] :
    Sheaf.Γ (SmallEtale.topology B (Spec (.of R)) hS)
      AddCommGrpCat.{u + 1} ≅
    (geometricPointSitePoint B (Spec (.of R)) hS s).sheafFiber.{u, u, u + 1, u + 1, u + 2}
      (A := AddCommGrpCat.{u + 1}) :=
  NatIso.ofComponents
    (fun F ↦ by
      letI := isIso_globalSectionsToPointFiber_app B R hS s hs F
      exact asIso ((globalSectionsToPointFiber B R hS s).app F))
    (by
      intro F G f
      exact (globalSectionsToPointFiber B R hS s).naturality f)

/-- The functor of global sections on étale sheaves of abelian groups over a strictly henselian
local ring is right exact. -/
@[stacks 03QO "exactness of global sections"]
instance globalSections_preservesFiniteColimits
    [StrictlyHenselianLocalRing R]
    [HasSheafify (SmallEtale.topology B (Spec (.of R)) hS)
      AddCommGrpCat.{u + 1}] :
    PreservesFiniteColimits
      (Sheaf.Γ (SmallEtale.topology B (Spec (.of R)) hS)
        AddCommGrpCat.{u + 1}) := by
  let s := closedGeometricPoint R
  have hs : s.LiesOver (IsLocalRing.closedPoint R) := closedGeometricPoint_liesOver R
  let Φ := geometricPointSitePoint B (Spec (.of R)) hS s
  have : PreservesFiniteColimits (Φ.sheafFiber (A := AddCommGrpCat.{u + 1})) := inferInstance
  exact preservesFiniteColimits_of_natIso
    (globalSectionsIsoPointFiber B R hS s hs).symm

end DCAG.StrictlyHenselian
