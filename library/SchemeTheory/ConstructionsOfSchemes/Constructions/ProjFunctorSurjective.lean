/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjFunctorSurjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTripleClassifyingMorphism
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTripleFunctorLaws
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTriplePullback
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjUniversalCompatible

/-!
# The classifying morphism of a pulled-back triple

Let `A = ⨁ 𝒜 n` be a graded ring and `d ≥ 1`. A *triple* on a scheme `Y`,
`DCAG.AlgebraicGeometry.ProjTripleClassifying.Triple`, defines a morphism `Y ⟶ U_d ⊆ Proj A`
([Stacks, Tag 01N8]). The morphism defined by the pullback of a triple along `h : Y' ⟶ Y` is `h`
followed by the morphism defined by the triple. The morphism defined by the universal family on
`U_d` is the identity. So every morphism into `U_d` is defined by a triple.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjClassifyingPullback.pullbackTwistComp`: the isomorphism
  `(h ≫ φ)⁎𝒪(c) ≅ h^*(φ⁎𝒪(c))`.

## Main results

* `DCAG.AlgebraicGeometry.ProjClassifyingPullback.isCompatible_pullbackSections`: compatibility is
  stable under pullback.
* `DCAG.AlgebraicGeometry.ProjClassifyingPullback.classifyingHom_pullbackSections`: the classifying
  morphism of a pullback.
* `DCAG.AlgebraicGeometry.ProjClassifyingPullback.classifyingHom_universalVeroneseSections`: the
  classifying morphism of the universal family.

## References

* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Tag 01N9](https://stacks.math.columbia.edu/tag/01N9)
* [Stacks Project, Tag 01NC](https://stacks.math.columbia.edu/tag/01NC)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite MonoidalCategory
open CategoryTheory.MonoidalCategory (tensorPow)
open AlgebraicGeometry
open AlgebraicGeometry.Proj (degreeOpen)
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open HomogeneousLocalization (Away)
open DCAG.Ample (IsInvertibleModule)
open DCAG.AlgebraicGeometry.MorphismToProjUniversal
open DCAG.AlgebraicGeometry.MorphismsIntoProj
open DCAG.AlgebraicGeometry.ProjChartAlphaInstance
open DCAG.AlgebraicGeometry.ProjDegreeOpenUniversalTriple (universalVeroneseSections
  iSup_nonvanishingOpen_psiSection_universalVeroneseSections_eq_top)
open DCAG.AlgebraicGeometry.ProjChartFromRatios (VeroneseSections)
open DCAG.AlgebraicGeometry.ProjChartPullbackCotensorator (pullbackCotensorator
  pullbackNatTensorPowIso_inv_succ)
open DCAG.AlgebraicGeometry.ProjChartRatioPullback (pullSection pullbackNatTensorPowIso
  top_le_preimage_top)
open DCAG.AlgebraicGeometry.ProjChartSectionPullback (pullbackNatTensorPowIso_inv_zero)
open DCAG.AlgebraicGeometry.ProjSectionsUnique (Pair)
open DCAG.AlgebraicGeometry.ProjTripleFunctorLaws (unitorPow_hom_app_pullSection_one)
open DCAG.AlgebraicGeometry.ProjTriplePullback (pullbackSections)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection)
open DCAG.NonvanishingOpen (nonvanishingOpen)
open DCAG.PullbackUnitSection (unitPullbackHom pullbackSectionHom_app)
open DCAG.TensorPowerTrivialize (resTop)
open DCAG.TensorSheafSpellingIso (pullbackCompIso pullbackCotensorator_leftUnitor)

universe u w

namespace DCAG.AlgebraicGeometry.ProjClassifyingPullback

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

attribute [local implicit_reducible] tensorPow

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {d : ℕ} {Y Y' : Scheme.{u}}

/-- Equal morphisms have equal pullbacks of a global section, up to the identification of the two
pulled-back modules. -/
theorem pullbackSectionHom_congr {X Z : Scheme.{u}} {k k' : Z ⟶ X} (hk : k = k')
    (M : X.Modules) (s : Γ(M, ⊤)) :
    Scheme.Modules.Hom.app
        (eqToHom (congrArg (fun m : Z ⟶ X ↦ (Scheme.Modules.pullback m).obj M) hk)) ⊤
        (pullbackSectionHom k M ⊤ ⊤ (by simp) s)
      = pullbackSectionHom k' M ⊤ ⊤ (by simp) s := by
  subst hk
  simp

/-- The isomorphism `(h ≫ φ)⁎𝒪(c) ≅ h^*(φ⁎𝒪(c))`. -/
def pullbackTwistComp (h : Y' ⟶ Y) (φ : Y ⟶ (degreeOpen 𝒜 d).toScheme) (c : ℤ) :
    pullbackTwist 𝒜 (h ≫ φ) c ≅ (Scheme.Modules.pullback h).obj (pullbackTwist 𝒜 φ c) :=
  eqToIso (congrArg
      (fun m : Y' ⟶ AlgebraicGeometry.Proj 𝒜 ↦
        (Scheme.Modules.pullback m).obj (twistingSheaf 𝒜 c))
      (Category.assoc h φ (degreeOpen 𝒜 d).ι)) ≪≫
    ((pullbackCompIso h (toProj 𝒜 φ)).app (twistingSheaf 𝒜 c)).symm

/-- The section of `𝒪(d)` attached to `f`, pulled back along `h ≫ φ`, is its pullback along `φ`,
pulled back along `h`. -/
private theorem pullbackTwistComp_hom_app_pullbackDegreeSection (h : Y' ⟶ Y)
    (φ : Y ⟶ (degreeOpen 𝒜 d).toScheme) (f : 𝒜 d) :
    (pullbackTwistComp 𝒜 h φ (d : ℤ)).hom.app ⊤ (pullbackDegreeSection 𝒜 (h ≫ φ) f)
      = pullbackSectionHom h (pullbackTwist 𝒜 φ (d : ℤ)) ⊤ ⊤ (by simp)
          (pullbackDegreeSection 𝒜 φ f) :=
  Eq.trans
    (congrArg
      (fun z : Γ((Scheme.Modules.pullback (h ≫ toProj 𝒜 φ)).obj (twistingSheaf 𝒜 (d : ℤ)), ⊤) ↦
        Scheme.Modules.Hom.app
          ((pullbackCompIso h (toProj 𝒜 φ)).app (twistingSheaf 𝒜 (d : ℤ))).inv ⊤ z)
      (pullbackSectionHom_congr (Category.assoc h φ (degreeOpen 𝒜 d).ι)
        (twistingSheaf 𝒜 (d : ℤ))
        (AlgebraicGeometry.ProjectiveSpectrum.Proj.degreeSection 𝒜 d f)))
    (DCAG.AlgebraicGeometry.ProjTripleFunctorLaws.pullbackSectionHom_comp h (toProj 𝒜 φ)
      (twistingSheaf 𝒜 (d : ℤ))
      (AlgebraicGeometry.ProjectiveSpectrum.Proj.degreeSection 𝒜 d f)).symm

/-- If `s = c • s'` on an open `W` of `Y`, for global sections of `L ^⊗ n` and a function `c` on
`W`, then the pullbacks along `h` satisfy `h^*s = h^♯(c) • h^*s'` on every open that maps into `W`.
-/
private theorem resTop_pullSection_eq_smul {L : Y.Modules} [IsInvertibleModule Y L] (h : Y' ⟶ Y)
    (n : ℕ) (s s' : Γ(tensorPow L n, ⊤)) {W : Y.Opens} {V : Y'.Opens} (hV : V ≤ h ⁻¹ᵁ W)
    (c : Γ(Y, W))
    (hss : resTop (tensorPow L n) s W = c • resTop (tensorPow L n) s' W) :
    resTop (tensorPow ((Scheme.Modules.pullback h).obj L) n) (pullSection h L n s) V
      = h.appLE W V hV c
        • resTop (tensorPow ((Scheme.Modules.pullback h).obj L) n)
            (pullSection h L n s') V := by
  have key : ∀ t : Γ(tensorPow L n, ⊤),
      resTop (tensorPow ((Scheme.Modules.pullback h).obj L) n) (pullSection h L n t) V
        = (pullbackNatTensorPowIso h L n).inv.app V
            (pullbackSectionHom h (tensorPow L n) W V hV
              (resTop (tensorPow L n) t W)) := fun t ↦
    Eq.trans
      (DCAG.TensorPowerTrivialize.resTop_app (pullbackNatTensorPowIso h L n).inv _ V)
      (congrArg (Scheme.Modules.Hom.app (pullbackNatTensorPowIso h L n).inv V)
        (Eq.trans
          (DCAG.AlgebraicGeometry.ProjChartCocycleMatch.resTop_pullbackSectionHom h
            (tensorPow L n) ⊤ (top_le_preimage_top h) (by simp) le_top t)
          (pullbackSectionHom_map h (tensorPow L n) ⊤ W le_top V hV (by simp) t).symm))
  rw [key s, key s', hss, pullbackSectionHom_smul]
  exact Scheme.Modules.Hom.app_smul _ _ _

/-- Equal morphisms induce the same map on functions. -/
private theorem appLE_congr {X Z : Scheme.{u}} {k k' : Z ⟶ X} (hk : k = k') (U : X.Opens)
    (V : Z.Opens) (e : V ≤ k ⁻¹ᵁ U) (e' : V ≤ k' ⁻¹ᵁ U) (u : Γ(X, U)) :
    k.appLE U V e u = k'.appLE U V e' u := by
  subst hk
  rfl

/-- If `(φ, α)` is compatible with `ψ`, then `(h ≫ φ, h^*α)` is compatible with `h^* ∘ ψ` in degree
one. -/
theorem pullbackSections_toFun_one {L : Y.Modules} [IsInvertibleModule Y L]
    (ψ : VeroneseSections 𝒜 d L) (p : Pair 𝒜 L d) (hp : IsCompatible 𝒜 ψ p) (h : Y' ⟶ Y)
    (x : 𝒜 (1 * d)) :
    (pullbackTwistComp 𝒜 h p.1 (d : ℤ) ≪≫ (Scheme.Modules.pullback h).mapIso p.2).hom.app ⊤
        ((twistCast 𝒜 (h ≫ p.1) (one_mul d)).hom.app ⊤ (psiPullbackHom 𝒜 (h ≫ p.1) 1 x))
      = (unitorPow ((Scheme.Modules.pullback h).obj L)).hom.app ⊤
          ((pullbackSections 𝒜 ψ h).toFun 1 x) := by
  have hx : (x : A) ∈ 𝒜 d := by simpa using x.2
  rw [twistCast_hom_app_psiPullbackHom 𝒜 (h ≫ p.1) x hx, Iso.trans_hom,
    Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply,
    pullbackTwistComp_hom_app_pullbackDegreeSection 𝒜 h p.1 ⟨(x : A), hx⟩,
    show (pullbackSections 𝒜 ψ h).toFun 1 x = pullSection h L 1 (ψ.toFun 1 x) from rfl,
    unitorPow_hom_app_pullSection_one h L (ψ.toFun 1 x), ← hp.1 x,
    twistCast_hom_app_psiPullbackHom 𝒜 p.1 x hx]
  exact (pullbackSectionHom_app h p.2.hom ⊤ ⊤ (by simp)
    (pullbackDegreeSection 𝒜 p.1 ⟨(x : A), hx⟩)).symm

/-- If `(φ, α)` is compatible with `ψ`, then on an open that `h ≫ φ` maps into `D₊(f)`, `h^*ψ(a)` is
`(h ≫ φ)^♯(a / fⁿ)` times `h^*ψ(f)ⁿ`. -/
theorem resTop_pullbackSections_toFun {L : Y.Modules} [IsInvertibleModule Y L]
    (ψ : VeroneseSections 𝒜 d L) (p : Pair 𝒜 L d) (hp : IsCompatible 𝒜 ψ p) (h : Y' ⟶ Y)
    (f : 𝒜 d) (V : Y'.Opens)
    (hV : V ≤ toProj 𝒜 (h ≫ p.1) ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A))
    (n : ℕ) (x : A) (hx : x ∈ 𝒜 (n • d)) (a : 𝒜 (n * d)) (hax : (a : A) = x) :
    resTop (tensorPow ((Scheme.Modules.pullback h).obj L) n)
        ((pullbackSections 𝒜 ψ h).toFun n a) V
      = (toProj 𝒜 (h ≫ p.1)).appLE (AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A)) V hV
          ((AlgebraicGeometry.Proj.awayToSection 𝒜 (f : A)).hom (Away.mk 𝒜 f.2 n x hx))
        • resTop (tensorPow ((Scheme.Modules.pullback h).obj L) n)
            ((pullbackSections 𝒜 ψ h).pow f.2 n) V := by
  have hVW : V ≤ h ⁻¹ᵁ (toProj 𝒜 p.1 ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A)) := hV
  have key := resTop_pullSection_eq_smul h n (ψ.toFun n a) (ψ.pow f.2 n) hVW _
    (hp.2 f _ le_rfl n x hx a hax)
  rw [show (pullbackSections 𝒜 ψ h).toFun n a = pullSection h L n (ψ.toFun n a) from rfl,
    show (pullbackSections 𝒜 ψ h).pow f.2 n = pullSection h L n (ψ.pow f.2 n) from rfl, key]
  refine congrArg
    (fun z : Γ(Y', V) ↦
      z • resTop (tensorPow ((Scheme.Modules.pullback h).obj L) n)
        (pullSection h L n (ψ.pow f.2 n)) V) ?_
  refine Eq.trans ?_ (appLE_congr (Category.assoc h p.1 (degreeOpen 𝒜 d).ι).symm
    (AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A)) V (by exact hV) hV _)
  refine Eq.trans ?_ (ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_comp_appLE h (toProj 𝒜 p.1)
      (AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A)) _ V le_rfl hVW)
    ((AlgebraicGeometry.Proj.awayToSection 𝒜 (f : A)).hom (Away.mk 𝒜 f.2 n x hx)))
  exact (CommRingCat.comp_apply _ _ _).symm

/-- If `(φ, α)` is compatible with `ψ`, then `(h ≫ φ, h^*α)` is compatible with `h^* ∘ ψ`. -/
theorem isCompatible_pullbackSections {L : Y.Modules} [IsInvertibleModule Y L]
    (ψ : VeroneseSections 𝒜 d L) (p : Pair 𝒜 L d) (hp : IsCompatible 𝒜 ψ p) (h : Y' ⟶ Y) :
    IsCompatible 𝒜 (pullbackSections 𝒜 ψ h)
      ⟨h ≫ p.1, pullbackTwistComp 𝒜 h p.1 (d : ℤ) ≪≫ (Scheme.Modules.pullback h).mapIso p.2⟩ :=
  ⟨fun x ↦ pullbackSections_toFun_one 𝒜 ψ p hp h x,
    resTop_pullbackSections_toFun 𝒜 ψ p hp h⟩

/-- The morphism `Y' ⟶ U_d` defined by the pullback of `ψ` along `h : Y' ⟶ Y` is `h` followed by the
morphism defined by `ψ`. -/
theorem classifyingHom_pullbackSections (hd : 0 < d) {L : Y.Modules} [IsInvertibleModule Y L]
    (ψ : VeroneseSections 𝒜 d L)
    (hgen : ⨆ f : 𝒜 d, nonvanishingOpen Y L (psiSection 𝒜 ψ f) = ⊤) (h : Y' ⟶ Y) :
    ProjTripleClassifying.classifyingHom 𝒜 hd (pullbackSections 𝒜 ψ h)
        (ProjTriplePullback.iSup_nonvanishingOpen_pullbackSections 𝒜 ψ h hgen)
      = h ≫ ProjTripleClassifying.classifyingHom 𝒜 hd ψ hgen :=
  (ProjTripleClassifying.eq_classifyingHom_of_isCompatible 𝒜 hd (pullbackSections 𝒜 ψ h)
    (ProjTriplePullback.iSup_nonvanishingOpen_pullbackSections 𝒜 ψ h hgen) _
    (isCompatible_pullbackSections 𝒜 ψ (ProjTripleClassifying.classifyingPair 𝒜 hd ψ hgen)
      (ProjTripleClassifying.isCompatible_classifyingPair 𝒜 hd ψ hgen) h)).symm

section Universal

variable {S : Type u} {ς : Type w} [CommRing S] [SetLike ς S] [AddSubgroupClass ς S]
  (𝒮 : ℕ → ς) [GradedRing 𝒮]

/-- The morphism defined by the universal family on `U_d` is the identity of `U_d`. -/
theorem classifyingHom_universalVeroneseSections (d : ℕ) (hd : 0 < d) :
    ProjTripleClassifying.classifyingHom 𝒮 hd
        (universalVeroneseSections 𝒮 d)
        (iSup_nonvanishingOpen_psiSection_universalVeroneseSections_eq_top 𝒮 d)
      = 𝟙 (degreeOpen 𝒮 d).toScheme :=
  (ProjTripleClassifying.eq_classifyingHom_of_isCompatible 𝒮 hd _ _ _
    (ProjUniversalCompatible.isCompatible_universalVeroneseSections 𝒮 d)).symm

end Universal

end DCAG.AlgebraicGeometry.ProjClassifyingPullback
