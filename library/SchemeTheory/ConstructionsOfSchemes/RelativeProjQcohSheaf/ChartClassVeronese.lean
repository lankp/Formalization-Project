/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/ChartClassVeronese.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.ChartClassifyingTransport

/-!
# The triple of a quadruple on an open of the base

Let `𝒜` be a quasi-coherent graded algebra on a scheme `S`, `V` an open of `S` and `g : T ⟶ V`. A
quadruple for `𝒜` over `T ⟶ V ⟶ S` gives a quadruple for the restriction `𝒜|_V`. The maps on
sections of the second are those of the first.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.baseUnit`: the section of the inverse image
  of a piece of `𝒜` given by a section of the piece.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.restrictUnit`: the restriction of a section of a
  piece of `𝒜`, as a section of the piece of the restriction.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.chartTwisting_sectionHom`: the maps on the sections
  over an open.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.chartTwisting_globalSectionHom`: the maps on global
  sections.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.veroneseSections_chartTwisting`: the triple of the
  quadruple for `𝒜|_V`.

## References

* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01NT](https://stacks.math.columbia.edu/tag/01NT)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01N4](https://stacks.math.columbia.edu/tag/01N4)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry DCAG.RingedSpace RingedSpaceModuleAdjunction
open DCAG.AlgebraicGeometry.RelativeProjBridge

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

namespace Twisting

variable {T X : Scheme.{u}} {f : T ⟶ X}
  {A B : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf X.toRingedSpace)} {d : ℤ}
  {L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

/-- Let `Φ : 𝒜 ⟶ ℬ` be a unital homomorphism of graded algebras and `χ` a map for `ℬ`. The map for
`𝒜` that `Φ` gives sends a section `a` to the image of `Φ(a)` under `χ`. -/
theorem algebraTransport_sectionHom (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B)
    (χ : Twisting f B d L) (i : ℤ) (W : (Opens X.toRingedSpace.carrier)ᵒᵖ)
    (a : (A.piece (i * d)).val.obj W) :
    (Twisting.algebraTransport Φ χ).sectionHom i W a =
      χ.sectionHom i W ((Φ.app (i * d)).val.app W a) := by
  rw [sectionHom_apply, sectionHom_apply, algebraTransport_app,
    SheafOfModules.comp_val_app_apply, pullbackUnit_naturality]

/-- The maps from the sections of the pieces of `𝒜` to the sections of the powers of `L` commute
with restriction. -/
theorem sectionHom_restrict (χ : Twisting f A d L) (i : ℤ)
    {W W' : (Opens X.toRingedSpace.carrier)ᵒᵖ} (h : W ⟶ W')
    (a : (A.piece (i * d)).val.obj W) :
    χ.sectionHom i W' ((A.piece (i * d)).val.restrictₛₗ h a)
      = ((laurent L).piece i).val.restrictₛₗ ((opensMap (ringedSpaceHom f)).op.map h)
          (χ.sectionHom i W a) := by
  rw [sectionHom_apply, sectionHom_apply, ← pullbackUnit_restrict]
  exact PresheafOfModules.restrictₛₗ_naturality_apply (χ.app i).val
    ((opensMap (ringedSpaceHom f)).op.map h) _

section BaseChange

variable {S S' T : Scheme.{u}} (g : S' ⟶ S) (f' : T ⟶ S')
  (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)) (d : ℤ)
  {L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

/-- The section over `g⁻¹(W)` of the inverse image of the piece of degree `m` of `𝒜` given by a
section over `W`. -/
def baseUnit (m : ℤ) (W : (Opens S.toRingedSpace.carrier)ᵒᵖ)
    (a : (A.piece m).val.obj W) :
    ((baseAlgebra g A).piece m).val.obj ((opensMap (ringedSpaceHom g)).op.obj W) :=
  pullbackUnit (ringedSpaceHom g) (A.piece m) W a

/-- Let `g : S' ⟶ S` and `f' : T ⟶ S'` be morphisms and `χ` a map for the inverse image `g^*𝒜`. The
map for `𝒜` over the composite sends a section `a` over `W` to the image under `χ` of the section
over `g⁻¹(W)` given by `a`. -/
theorem baseChangeUp_sectionHom (χ : Twisting f' (baseAlgebra g A) d L) (i : ℤ)
    (W : (Opens S.toRingedSpace.carrier)ᵒᵖ) (a : (A.piece (i * d)).val.obj W) :
    (χ.baseChangeUp g f' A d).sectionHom i W a =
      χ.sectionHom i ((opensMap (ringedSpaceHom g)).op.obj W)
        (baseUnit g A (i * d) W a) :=
  congrArg
    (fun z : ((pullbackFunctor (ringedSpaceHom f')).obj
        ((baseAlgebra g A).piece (i * d))).val.obj
          ((opensMap (ringedSpaceHom f')).op.obj ((opensMap (ringedSpaceHom g)).op.obj W)) =>
      (χ.app i).val.app
        ((opensMap (ringedSpaceHom f')).op.obj ((opensMap (ringedSpaceHom g)).op.obj W)) z)
    (DCAG.PullbackCompMonoidal.comparison_pullbackUnit (ringedSpaceHom g) (ringedSpaceHom f')
      (A.piece (i * d)) W a)

/-- A map for `𝒜` over a composite is recovered from its map for the inverse image of `𝒜`. -/
theorem baseChangeUp_baseChangeDown (ψ : Twisting (f' ≫ g) A d L) :
    (ψ.baseChangeDown g f' A d).baseChangeUp g f' A d = ψ :=
  (Twisting.baseChangeEquiv g f' A d).apply_symm_apply ψ

end BaseChange

end Twisting

/-- If there is at most one morphism between two objects, then a composite of restrictions between
them is any given restriction. -/
private theorem restrictₛₗ_restrictₛₗ_apply_of_subsingleton {C : Type*} [Category C]
    {R : Cᵒᵖ ⥤ RingCat} (M : PresheafOfModules R) {X Y Z : Cᵒᵖ} [Subsingleton (X ⟶ Z)]
    (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) (h : X ⟶ Z) (a : M.obj X) :
    M.restrictₛₗ g₂ (M.restrictₛₗ g₁ a) = M.restrictₛₗ h a := by
  rw [PresheafOfModules.restrictₛₗ_apply, PresheafOfModules.restrictₛₗ_apply,
    PresheafOfModules.restrictₛₗ_apply, ← PresheafOfModules.map_comp_apply,
    Subsingleton.elim (g₁ ≫ g₂) h]

section Restrict

variable {S X : Scheme.{u}} (A : SheafGradedAlgebra S) (f : X ⟶ S) [IsOpenImmersion f]

/-- The section over `f⁻¹(W)` of the restriction of the piece of degree `n` of `𝒜` along an open
immersion `f`, given by a section over `W`. -/
def restrictUnit (n : ℤ) (W : Opens S.toRingedSpace.carrier)
    (a : ((situationAlgebra A).piece n).val.obj (op W)) :
    ((situationAlgebra (A.restrict f)).piece n).val.obj
      (op ((opensMap (ringedSpaceHom f)).obj W)) :=
  ((restrictUnitalHom A f).app n).val.app (op W) a

/-- The comparison of the inverse image with the restriction along an open immersion sends the
section given by `a` to the section given by `a`. -/
theorem restrictPullbackUnitalHom_app_baseUnit (n : ℤ) (W : Opens S.toRingedSpace.carrier)
    (a : ((situationAlgebra A).piece n).val.obj (op W)) :
    ((restrictPullbackUnitalHom A f).app n).val.app
        ((opensMap (ringedSpaceHom f)).op.obj (op W))
        (Twisting.baseUnit f (situationAlgebra A) n (op W) a)
      = restrictUnit A f n W a :=
  DCAG.RingedSpace.transposeApp_pullbackUnit (ringedSpaceHom f) (restrictUnitalHom A f) n W a

/-- The inverse of the comparison of the inverse image with the restriction sends the section given
by `a` to the section given by `a`. -/
theorem unitalHomInverse_restrictPullbackUnitalHom_app (n : ℤ)
    (W : Opens S.toRingedSpace.carrier)
    (a : ((situationAlgebra A).piece n).val.obj (op W)) :
    ((unitalHomInverse (restrictPullbackUnitalHom A f)
          (isIso_restrictPullbackUnitalHom_app_forall A f)).app n).val.app
        ((opensMap (ringedSpaceHom f)).op.obj (op W))
        (restrictUnit A f n W a)
      = Twisting.baseUnit f (situationAlgebra A) n (op W) a := by
  have := isIso_restrictPullbackUnitalHom_app_forall A f n
  rw [← restrictPullbackUnitalHom_app_baseUnit A f n W a, unitalHomInverse_app]
  exact val_app_roundtrip ((restrictPullbackUnitalHom A f).app n)
    (inv ((restrictPullbackUnitalHom A f).app n)) (IsIso.hom_inv_id _) _ _

/-- For an open immersion `f : X ⟶ S`, the section of the restriction of `𝒜` given by a section `a`
over the image of `X` is `a`. -/
theorem restrictUnit_image_top (n : ℤ)
    (hpre : (opensMap (ringedSpaceHom f)).obj (f ''ᵁ (⊤ : Opens X.toRingedSpace.carrier))
      = (⊤ : Opens X.toRingedSpace.carrier))
    (a : ((situationAlgebra A).piece n).val.obj
      (op (f ''ᵁ (⊤ : Opens X.toRingedSpace.carrier)))) :
    ((situationAlgebra (A.restrict f)).piece n).val.restrictₛₗ (eqToHom (congrArg op hpre))
        (restrictUnit A f n (f ''ᵁ (⊤ : Opens X.toRingedSpace.carrier)) a) = a := by
  exact (restrictₛₗ_restrictₛₗ_apply_of_subsingleton ((situationAlgebra A).piece n).val
    (homOfLE (f.image_preimage_le (f ''ᵁ (⊤ : Opens X.toRingedSpace.carrier)))).op
    (homOfLE (f.image_mono
      (le_of_eq (f.preimage_image_eq (⊤ : Opens X.toRingedSpace.carrier)).symm))).op
    (𝟙 _) a).trans (by rw [PresheafOfModules.restrictₛₗ_apply]; simp)

end Restrict

/-- The inverse image of the image of `V` in `S` is `V`. -/
private theorem preimage_image_top_eq {S : Scheme.{u}} (V : S.Opens) :
    (opensMap (ringedSpaceHom V.ι)).obj (V.ι ''ᵁ (⊤ : Opens V.toScheme.toRingedSpace.carrier))
      = (⊤ : Opens V.toScheme.toRingedSpace.carrier) :=
  V.ι.preimage_image_eq _

section Chart

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (V : S.Opens) {k : ℤ} {T : Scheme.{u}}
  (gV : T ⟶ V.toScheme)
  {L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

/-- Let `ψ` be a map for `𝒜` over `T ⟶ V ⟶ S`. The map for the restriction `𝒜|_V` sends the section
given by a section `a` of `𝒜` over an open `W` to the image of `a` under `ψ`. -/
theorem chartTwisting_sectionHom (ψ : Twisting (gV ≫ V.ι) (situationAlgebra A) k L) (n : ℤ)
    (W : Opens S.toRingedSpace.carrier)
    (a : ((situationAlgebra A).piece (n * k)).val.obj (op W)) :
    (Twisting.algebraTransport
          (unitalHomInverse (restrictPullbackUnitalHom A V.ι)
            (isIso_restrictPullbackUnitalHom_app_forall A V.ι))
          (ψ.baseChangeDown V.ι gV (situationAlgebra A) k)).sectionHom n
        (op ((opensMap (ringedSpaceHom V.ι)).obj W))
        (restrictUnit A V.ι (n * k) W a)
      = ψ.sectionHom n (op W) a :=
  (Twisting.algebraTransport_sectionHom _ (ψ.baseChangeDown V.ι gV (situationAlgebra A) k) n
        (op ((opensMap (ringedSpaceHom V.ι)).obj W)) (restrictUnit A V.ι (n * k) W a)).trans
    ((congrArg
          (fun z : ((baseAlgebra V.ι (situationAlgebra A)).piece (n * k)).val.obj
              (op ((opensMap (ringedSpaceHom V.ι)).obj W)) =>
            (ψ.baseChangeDown V.ι gV (situationAlgebra A) k).sectionHom n
              (op ((opensMap (ringedSpaceHom V.ι)).obj W)) z)
          (unitalHomInverse_restrictPullbackUnitalHom_app A V.ι (n * k) W a)).trans
      ((Twisting.baseChangeUp_sectionHom V.ι gV (situationAlgebra A) k
            (ψ.baseChangeDown V.ι gV (situationAlgebra A) k) n (op W) a).symm.trans
        (congrArg
          (fun χ : Twisting (gV ≫ V.ι) (situationAlgebra A) k L ↦ χ.sectionHom n (op W) a)
          (Twisting.baseChangeUp_baseChangeDown V.ι gV (situationAlgebra A) k ψ))))

/-- Let `ψ` be a map for `𝒜` over `T ⟶ V ⟶ S`. The map for the restriction `𝒜|_V` sends a global
section, that is, a section `a` of `𝒜` over the image of `V`, to the image of `a` under `ψ`. -/
theorem chartTwisting_globalSectionHom (ψ : Twisting (gV ≫ V.ι) (situationAlgebra A) k L) (n : ℤ)
    (a : ((situationAlgebra (A.restrict V.ι)).piece (n * k)).val.obj
      (op (⊤ : Opens V.toScheme.toRingedSpace.carrier)))
    (e : (op ((opensMap (ringedSpaceHom (gV ≫ V.ι))).obj
            (V.ι ''ᵁ (⊤ : Opens V.toScheme.toRingedSpace.carrier)))
          : (Opens T.toRingedSpace.carrier)ᵒᵖ) ⟶ op (⊤ : Opens T.toRingedSpace.carrier)) :
    (Twisting.algebraTransport
          (unitalHomInverse (restrictPullbackUnitalHom A V.ι)
            (isIso_restrictPullbackUnitalHom_app_forall A V.ι))
          (ψ.baseChangeDown V.ι gV (situationAlgebra A) k)).globalSectionHom n a
      = ((laurent L).piece n).val.restrictₛₗ e
          (ψ.sectionHom n (op (V.ι ''ᵁ (⊤ : Opens V.toScheme.toRingedSpace.carrier))) a) := by
  have hpre := preimage_image_top_eq V
  have h1 := Twisting.sectionHom_restrict
    (Twisting.algebraTransport
      (unitalHomInverse (restrictPullbackUnitalHom A V.ι)
        (isIso_restrictPullbackUnitalHom_app_forall A V.ι))
      (ψ.baseChangeDown V.ι gV (situationAlgebra A) k)) n
    (eqToHom (congrArg op hpre))
    (restrictUnit A V.ι (n * k) (V.ι ''ᵁ (⊤ : Opens V.toScheme.toRingedSpace.carrier)) a)
  rw [restrictUnit_image_top A V.ι (n * k) hpre a,
    chartTwisting_sectionHom A V gV ψ n
      (V.ι ''ᵁ (⊤ : Opens V.toScheme.toRingedSpace.carrier)) a] at h1
  rw [Twisting.globalSectionHom_apply, h1]
  exact (restrictₛₗ_restrictₛₗ_apply_of_subsingleton ((laurent L).piece n).val _ _ e _)

end Chart

section Veronese

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (V : S.Opens) {k : ℕ} {T : Scheme.{u}}
  (gV : T ⟶ V.toScheme) {L : T.Modules} [DCAG.Ample.IsInvertibleModule T L]

/-- Let `ψ` be a map for `𝒜` over `T ⟶ V ⟶ S`. The triple of the map for the restriction `𝒜|_V`
sends an element `a` of degree `n d` to the image of `a` under `ψ`, under the isomorphism of the two
descriptions of `L^{⊗n}`. -/
theorem veroneseSections_chartTwisting
    (ψ : Twisting (gV ≫ V.ι) (situationAlgebra A) (k : ℤ) L) (n : ℕ)
    (a : (A.restrict V.ι).grading (⊤ : V.toScheme.Opens) (n * k))
    (e : (op ((opensMap (ringedSpaceHom (gV ≫ V.ι))).obj
            (V.ι ''ᵁ (⊤ : Opens V.toScheme.toRingedSpace.carrier)))
          : (Opens T.toRingedSpace.carrier)ᵒᵖ) ⟶ op (⊤ : Opens T.toRingedSpace.carrier)) :
    (veroneseSections (Twisting.algebraTransport
          (unitalHomInverse (restrictPullbackUnitalHom A V.ι)
            (isIso_restrictPullbackUnitalHom_app_forall A V.ι))
          (ψ.baseChangeDown V.ι gV (situationAlgebra A) (k : ℤ)))).toFun n a
      = (DCAG.AlgebraicGeometry.CoherentMulSections.powCompare L n).inv.app ⊤
          (((laurent L).piece (n : ℤ)).val.restrictₛₗ e
            (ψ.sectionHom (n : ℤ)
              (op (V.ι ''ᵁ (⊤ : Opens V.toScheme.toRingedSpace.carrier)))
              ((a : (A.restrict V.ι).sectionRing (⊤ : V.toScheme.Opens)) (n * k)))) :=
  congrArg (fun z ↦ (DCAG.AlgebraicGeometry.CoherentMulSections.powCompare L n).inv.app ⊤ z)
    (chartTwisting_globalSectionHom A V gV ψ (n : ℤ)
      ((a : (A.restrict V.ι).sectionRing (⊤ : V.toScheme.Opens)) (n * k)) e)

/-- The inverse image in `T` of the image of `V` in `S` is `T`, for a morphism `T ⟶ V ⟶ S`. -/
theorem top_le_preimage_image_top :
    (⊤ : Opens T.toRingedSpace.carrier) ≤
      (opensMap (ringedSpaceHom (gV ≫ V.ι))).obj
        (V.ι ''ᵁ (⊤ : Opens V.toScheme.toRingedSpace.carrier)) := by
  have hpre := preimage_image_top_eq V
  refine le_of_eq ?_
  rw [show (opensMap (ringedSpaceHom (gV ≫ V.ι))).obj
        (V.ι ''ᵁ (⊤ : Opens V.toScheme.toRingedSpace.carrier))
      = (opensMap (ringedSpaceHom gV)).obj
        ((opensMap (ringedSpaceHom V.ι)).obj
          (V.ι ''ᵁ (⊤ : Opens V.toScheme.toRingedSpace.carrier))) from rfl, hpre]
  exact (Twisting.preimage_top gV).symm

/-- The maps from the pieces of `𝒜(W)` to the sections of the powers of `L` commute with the
restriction to a smaller open. -/
theorem sectionHom_resPiece {g : T ⟶ S} (ψ : Twisting g (situationAlgebra A) (k : ℤ) L) (n : ℕ)
    {W W' : S.Opens} (h : W' ≤ W) (a : A.sectionPieces W (n * k)) :
    ψ.sectionHom (n : ℤ) (op W') (A.resPiece h (n * k) a)
      = ((laurent L).piece (n : ℤ)).val.restrictₛₗ
          ((opensMap (ringedSpaceHom g)).op.map (homOfLE h).op)
          (ψ.sectionHom (n : ℤ) (op W) a) :=
  Twisting.sectionHom_restrict ψ (n : ℤ) (homOfLE h).op a

end Veronese

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
