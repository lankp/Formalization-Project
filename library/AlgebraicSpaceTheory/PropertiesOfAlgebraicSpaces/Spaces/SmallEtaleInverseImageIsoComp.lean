/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleInverseImageIsoComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafOfDifferentialsComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartCorrespondenceComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCompTransport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRestrictionAdjunction
public import Preliminaries.Categories.Shift.DetectingCommShift

/-!
# Restriction of sheaves along a composite of étale morphisms

Let $h : D → A$ and $g : A → C$ be étale morphisms of algebraic spaces over $S$. For an étale
morphism the restriction of sheaves of sets on the small étale sites is left adjoint to the direct
image. The unit of this adjunction for $g ∘ h$ is the composite of the units for $g$ and $h$ and the
isomorphism of $g_*h_*$ with $(g ∘ h)_*$.

## Main results

* `AlgebraicGeometry.Space.spacesEtalePostcompBaseChangeAdjunction_counit_comp`: the statement for
  the counits of the adjunctions of sites.
* `AlgebraicGeometry.Space.smallEtaleSetRestrictionAdjunction_unit_comp`: the unit for $g ∘ h$.

## References

* [Stacks Project, Tag 03LQ](https://stacks.math.columbia.edu/tag/03LQ)
* [Stacks Project, Tag 03LP](https://stacks.math.columbia.edu/tag/03LP)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03D3](https://stacks.math.columbia.edu/tag/03D3)
-/

@[expose] public section

open CategoryTheory Opposite
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

namespace CategoryTheory

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

/-! ### Categories -/

/-- Equal morphisms may be exchanged as fourth factor of a composite of five. -/
theorem comp_congr_of_eq₅ {CC : Type u₁} [Category.{v₁} CC] {O₀ O₁ O₂ O₃ O₄ O₅ : CC}
    (a : O₀ ⟶ O₁) (b : O₁ ⟶ O₂) (c : O₂ ⟶ O₃) (e : O₄ ⟶ O₅) {d d' : O₃ ⟶ O₄}
    (hd : d = d') : (a ≫ b ≫ c ≫ d) ≫ e = a ≫ b ≫ c ≫ d' ≫ e := by
  rw [hd, Category.assoc, Category.assoc, Category.assoc]

/-- A composite of three morphisms and an isomorphism `e`, computed from five commutative squares
and triangles. -/
theorem comp_eq_of_factorizations₅ {XX : Type u₁} [Category.{v₁} XX] {YY : Type u₂}
    [Category.{v₂} YY] (Rg : XX ⥤ YY) {A₁ A₂ A₃ : XX} {O₀ O₃ O₄ O₅ O₆ : YY}
    {ug : O₀ ⟶ Rg.obj A₁} {uh : A₁ ⟶ A₂} {ch : A₂ ⟶ A₃} {Fa : A₁ ⟶ A₃}
    {k : Rg.obj A₂ ⟶ O₃} {e : O₃ ⟶ O₄} {cg : Rg.obj A₃ ⟶ O₅} {m₃ : O₅ ⟶ O₄}
    {cg' : Rg.obj A₁ ⟶ O₆} {m₂ : O₆ ⟶ O₅} {m₁ : O₀ ⟶ O₆} {U : O₀ ⟶ O₃} {Z : O₀ ⟶ O₄}
    (hA : U ≫ e = Z) (hcomp : Rg.map ch ≫ cg ≫ m₃ = k ≫ e) (hB : uh ≫ ch = Fa)
    (hnat : Rg.map Fa ≫ cg = cg' ≫ m₂) (hC : ug ≫ cg' = m₁) (hmul : m₁ ≫ m₂ ≫ m₃ = Z) :
    (ug ≫ Rg.map uh ≫ k) ≫ e = U ≫ e := by
  rw [hA, Category.assoc, Category.assoc, ← hcomp, ← Category.assoc (Rg.map uh),
    ← Rg.map_comp, hB, ← Category.assoc (Rg.map Fa), hnat, Category.assoc,
    ← Category.assoc ug, hC, hmul]

namespace Equivalence

variable {S₁ : Type u₁} [Category.{v₁} S₁] {S₂ : Type u₂} [Category.{v₂} S₂]
  {T₁ : Type u₃} [Category.{v₃} T₁] {T₂ : Type u₄} [Category.{v₄} T₂]

/-- Let `η` be a natural transformation from the identity to $R ∘ L$ and conjugate it by two
equivalences. At an object in the image of the second equivalence the result is the image of a
component of `η`. -/
theorem conjugate_unit_app_functor (e₁ : S₁ ≌ T₁) (e₂ : S₂ ≌ T₂)
    (L : S₂ ⥤ S₁) (R : S₁ ⥤ S₂) (η : 𝟭 S₂ ⟶ L ⋙ R) (H : S₂) :
    e₂.counitIso.inv.app (e₂.functor.obj H) ≫
        e₂.functor.map (η.app (e₂.inverse.obj (e₂.functor.obj H))) ≫
        e₂.functor.map (R.map (e₁.unitIso.hom.app
          (L.obj (e₂.inverse.obj (e₂.functor.obj H))))) ≫
        e₂.functor.map (R.map (e₁.inverse.map (e₁.functor.map
          (L.map (e₂.unitIso.inv.app H))))) ≫
        e₂.functor.map (R.map (e₁.unitIso.inv.app (L.obj H))) =
      e₂.functor.map (η.app H) := by
  have hnat : η.app (e₂.inverse.obj (e₂.functor.obj H)) ≫
        R.map (L.map (e₂.unitIso.inv.app H)) =
      e₂.unitIso.inv.app H ≫ η.app H := (η.naturality (e₂.unitIso.inv.app H)).symm
  simp [← Functor.map_comp, Equivalence.counitInv_app_functor, hnat]

end Equivalence

namespace Adjunction

/-- The unit of the composite of two adjunctions, with the right adjoint replaced by an isomorphic
functor. -/
theorem comp_ofNatIsoRight_unit_app {CC : Type u₁} [Category.{v₁} CC] {DD : Type u₂}
    [Category.{v₂} DD] {EE : Type u₃} [Category.{v₃} EE] {F : CC ⥤ DD} {G : DD ⥤ CC}
    {F' : DD ⥤ EE} {G' : EE ⥤ DD} {K : EE ⥤ CC} (adj₁ : F ⊣ G) (adj₂ : F' ⊣ G')
    (iso : G' ⋙ G ≅ K) (X : CC) :
    ((adj₁.comp adj₂).ofNatIsoRight iso).unit.app X =
      adj₁.unit.app X ≫ G.map (adj₂.unit.app (F.obj X)) ≫ iso.hom.app (F'.obj (F.obj X)) := by
  simp [Adjunction.comp_unit_app]

end Adjunction

end CategoryTheory

namespace DCAG.Sheaves.RingedToposModules

universe w w' v uu v' u'

variable {CC : Type uu} [Category.{v} CC] {DD : Type u'} [Category.{v'} DD]
  {J : GrothendieckTopology CC} {K : GrothendieckTopology DD}
  [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [K.HasSheafCompose (forget AddCommGrpCat.{w'})]
  (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w')))
  (O : Sheaf K RingCat.{w'})

/-- The unit of the adjunction of $f^{-1}$ and $f_*$ on sheaves of modules is on the underlying
sheaves of sets the unit for sheaves of sets. -/
theorem moduleSheafFunctor_map_inverseImageAdjDirectImageModules_unit_app
    (G : SheafOfModules.{w'} O) :
    (Sheaf.moduleSheafFunctor O).map ((inverseImageAdjDirectImageModules f O).unit.app G) =
      f.adj.unit.app (Sheaf.moduleSheaf O G) := by
  change (Sheaf.moduleSheafFunctor O).map
      (toposModulesHomEquiv f O G ((inverseImageModules f O).obj G) (𝟙 _)) = _
  rw [moduleSheafFunctor_map_toposModulesHomEquiv]
  change (f.adj.homEquiv (Sheaf.moduleSheaf O G)
    (Sheaf.moduleSheaf (inverseImageRingSheaf f O)
      ((inverseImageModules f O).obj G))) (𝟙 _) = _
  exact f.adj.homEquiv_id _

end DCAG.Sheaves.RingedToposModules

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {A C D : AlgebraicSpaces B S hS} (h : D ⟶ A) (g : A ⟶ C)
    (hh : IsEtale B S hS h.hom) (hg : IsEtale B S hS g.hom)
    (hhg : IsEtale B S hS (h ≫ g).hom)

/-! ### Sheaves on the sites of algebraic spaces -/

/-- The inverse of the isomorphism of base changes along $g ∘ h$, followed by the projections for
$h$ and $g$, is the projection for $g ∘ h$. -/
private theorem spacesBaseChange_comp_inv_projection (W : SpacesEtale B S hS C) :
    (SpacesEtale.toSpaces B S hS D).map ((spacesBaseChangeComp B S hS h g).inv.app W) ≫
        (spacesBaseChange B S hS h).projection.app ((spacesBaseChange B S hS g).functor.obj W) ≫
        (spacesBaseChange B S hS g).projection.app W =
      (spacesBaseChange B S hS (h ≫ g)).projection.app W := by
  have hcancel : (SpacesEtale.toSpaces B S hS D).map
        ((spacesBaseChangeComp B S hS h g).inv.app W) ≫
      Over.Hom.left ((spacesBaseChangeComp B S hS h g).hom.app W).hom = 𝟙 _ :=
    ((SpacesEtale.toSpaces B S hS D).map_comp _ _).symm.trans
      ((congrArg _ (Iso.inv_hom_id_app _ W)).trans (CategoryTheory.Functor.map_id _ _))
  refine (congrArg (fun m ↦ (SpacesEtale.toSpaces B S hS D).map
      ((spacesBaseChangeComp B S hS h g).inv.app W) ≫ m)
    (spacesBaseChange_comp_projection B S hS h g W).symm).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg
    (fun m ↦ m ≫ (spacesBaseChange B S hS (h ≫ g)).projection.app W) hcancel).trans
    (Category.id_comp _))

/-- The counit of the adjunction of composition with $g ∘ h$ and base change is the composite of the
counits for $h$ and $g$ and the isomorphism of the base changes. -/
theorem spacesEtalePostcompBaseChangeAdjunction_counit_comp (W : SpacesEtale B S hS C) :
    (spacesEtalePostcomp B S hS (h ≫ g) hhg).map
          ((spacesBaseChangeComp B S hS h g).inv.app W) ≫
        (spacesEtalePostcomp B S hS g hg).map
          ((spacesEtalePostcompBaseChangeAdjunction B S hS h hh).counit.app
            ((spacesBaseChange B S hS g).functor.obj W)) ≫
        (spacesEtalePostcompBaseChangeAdjunction B S hS g hg).counit.app W =
      (spacesEtalePostcompBaseChangeAdjunction B S hS (h ≫ g) hhg).counit.app W := by
  have hgamma : (SpacesEtale.toSpaces B S hS C).map
        ((spacesEtalePostcomp B S hS (h ≫ g) hhg).map
          ((spacesBaseChangeComp B S hS h g).inv.app W)) =
      (SpacesEtale.toSpaces B S hS D).map
        ((spacesBaseChangeComp B S hS h g).inv.app W) := rfl
  have halpha : (SpacesEtale.toSpaces B S hS C).map
        ((spacesEtalePostcomp B S hS g hg).map
          ((spacesEtalePostcompBaseChangeAdjunction B S hS h hh).counit.app
            ((spacesBaseChange B S hS g).functor.obj W))) =
      (spacesBaseChange B S hS h).projection.app
        ((spacesBaseChange B S hS g).functor.obj W) :=
    toSpaces_map_spacesEtalePostcompBaseChangeAdjunction_counit B S hS h hh
      ((spacesBaseChange B S hS g).functor.obj W)
  apply (SpacesEtale.toSpaces B S hS C).map_injective
  refine Eq.trans ?_ (toSpaces_map_spacesEtalePostcompBaseChangeAdjunction_counit
    B S hS (h ≫ g) hhg W).symm
  refine Eq.trans (CategoryTheory.Functor.map_comp _ _ _) ?_
  refine Eq.trans (congrArg₂ (fun p q ↦ p ≫ q) hgamma
    ((CategoryTheory.Functor.map_comp _ _ _).trans
      (congrArg₂ (fun p q ↦ p ≫ q) halpha
        (toSpaces_map_spacesEtalePostcompBaseChangeAdjunction_counit B S hS g hg W)))) ?_
  exact spacesBaseChange_comp_inv_projection B S hS h g W

/-- On the sites of algebraic spaces étale over $C$ and $D$: the unit of restriction and direct
image for $g ∘ h$ is the composite of the units for $g$ and $h$ and the isomorphism of $g_*h_*$ with
$(g ∘ h)_*$. -/
theorem spacesEtalePostcompSheafAdjunction_unit_comp
    (P : Sheaf (SpacesEtale.topology B S hS C) (Type u)) :
    (spacesEtalePostcompSheafAdjunction B S hS (Type u) g hg).unit.app P ≫
        (spacesSetBaseChange B S hS g).map
          ((spacesEtalePostcompSheafAdjunction B S hS (Type u) h hh).unit.app
            ((spacesEtaleSetRestriction B S hS g hg).obj P)) ≫
        (spacesBaseChangePushforwardCompTypeU B S hS h g).hom.app
          ((spacesEtaleSetRestriction B S hS (h ≫ g) hhg).obj P) =
      (spacesEtalePostcompSheafAdjunction B S hS (Type u) (h ≫ g) hhg).unit.app P := by
  refine Sheaf.hom_ext_sections (fun W x ↦ ?_)
  change P.obj.map ((spacesEtalePostcomp B S hS (h ≫ g) hhg).map
          ((spacesBaseChangeComp B S hS h g).inv.app W.unop)).op
        (P.obj.map ((spacesEtalePostcomp B S hS g hg).map
            ((spacesEtalePostcompBaseChangeAdjunction B S hS h hh).counit.app
              ((spacesBaseChange B S hS g).functor.obj W.unop))).op
          (P.obj.map ((spacesEtalePostcompBaseChangeAdjunction B S hS g hg).counit.app
            W.unop).op x)) =
      P.obj.map ((spacesEtalePostcompBaseChangeAdjunction B S hS (h ≫ g) hhg).counit.app
        W.unop).op x
  refine Eq.trans (congrArg (fun y ↦ P.obj.map ((spacesEtalePostcomp B S hS (h ≫ g) hhg).map
        ((spacesBaseChangeComp B S hS h g).inv.app W.unop)).op y)
    (Functor.map_comp_apply P.obj _ _ x).symm) ?_
  refine Eq.trans (Functor.map_comp_apply P.obj _ _ x).symm ?_
  exact congrArg (fun m ↦ P.obj.map (Quiver.Hom.op m) x)
    (spacesEtalePostcompBaseChangeAdjunction_counit_comp B S hS h g hh hg hhg W.unop)

/-! ### The unit on the small étale sites -/

/-- The unit of restriction and direct image on the small étale sites, as the conjugate of the unit
on the sites of algebraic spaces. -/
private theorem smallEtaleSetRestrictionAdjunction_unit_app
    (G : Sheaf (SmallEtale.topology B S hS A.1) (Type u)) :
    (smallEtaleSetRestrictionAdjunction B S hS h hh).unit.app G =
      (smallEtaleComparisonRestriction B S hS A).asEquivalence.counitIso.inv.app G ≫
        (smallEtaleComparisonRestriction B S hS A).map
          ((spacesEtalePostcompSheafAdjunction B S hS (Type u) h hh).unit.app
            ((smallEtaleComparisonRestriction B S hS A).asEquivalence.inverse.obj G)) ≫
        (smallEtaleComparisonRestriction B S hS A).map
          ((spacesSetBaseChange B S hS h).map
            ((smallEtaleComparisonRestriction B S hS D).asEquivalence.unitIso.hom.app
              ((spacesEtaleSetRestriction B S hS h hh).obj
                ((smallEtaleComparisonRestriction B S hS A).asEquivalence.inverse.obj G)))) ≫
        (smallEtaleDirectImage B S hS h).map
          ((smallEtaleSetRestriction B S hS h hh).map
            ((smallEtaleComparisonRestriction B S hS A).asEquivalence.counitIso.hom.app G)) :=
  rfl

/-- The last factor of the unit on the small étale sites, at the restriction of a sheaf `H` on the
site of algebraic spaces étale over $A$. -/
private theorem smallEtaleDirectImage_map_counit_app
    (H : Sheaf (SpacesEtale.topology B S hS A) (Type u)) :
    (smallEtaleDirectImage B S hS h).map
        ((smallEtaleSetRestriction B S hS h hh).map
          ((smallEtaleComparisonRestriction B S hS A).asEquivalence.counitIso.hom.app
            ((smallEtaleComparisonRestriction B S hS A).obj H))) =
      (smallEtaleComparisonRestriction B S hS A).map
        ((spacesSetBaseChange B S hS h).map
          ((smallEtaleComparisonRestriction B S hS D).asEquivalence.inverse.map
            ((smallEtaleComparisonRestriction B S hS D).map
              ((spacesEtaleSetRestriction B S hS h hh).map
                ((smallEtaleComparisonRestriction B S hS A).asEquivalence.unitIso.inv.app
                  H))))) := by
  let e := (smallEtaleComparisonRestriction B S hS A).asEquivalence
  have h₁ : (smallEtaleSetRestriction B S hS h hh).map
        ((smallEtaleComparisonRestriction B S hS A).map (e.unitIso.inv.app H)) =
      (smallEtaleComparisonRestriction B S hS D).map
        ((spacesEtaleSetRestriction B S hS h hh).map (e.unitIso.inv.app H)) := rfl
  exact (congrArg (fun m ↦ (smallEtaleDirectImage B S hS h).map
      ((smallEtaleSetRestriction B S hS h hh).map m)) (e.counit_app_functor H)).trans
    (congrArg (fun m ↦ (smallEtaleDirectImage B S hS h).map m) h₁)

/-- The unit of restriction and direct image on the small étale sites is the restriction of the one
on the sites of algebraic spaces. -/
theorem smallEtaleSetRestrictionAdjunction_unit_comparison
    (H : Sheaf (SpacesEtale.topology B S hS A) (Type u)) :
    (smallEtaleSetRestrictionAdjunction B S hS h hh).unit.app
          ((smallEtaleComparisonRestriction B S hS A).obj H) ≫
        (smallToposMorphismTypeUComparison B S hS h).hom.app
          ((spacesEtaleSetRestriction B S hS h hh).obj H) =
      (smallEtaleComparisonRestriction B S hS A).map
        ((spacesEtalePostcompSheafAdjunction B S hS (Type u) h hh).unit.app H) := by
  have hcmp : (smallToposMorphismTypeUComparison B S hS h).hom.app
        ((spacesEtaleSetRestriction B S hS h hh).obj H) =
      (smallEtaleComparisonRestriction B S hS A).map
        ((spacesSetBaseChange B S hS h).map
          ((smallEtaleComparisonRestriction B S hS D).asEquivalence.unitIso.inv.app
            ((spacesEtaleSetRestriction B S hS h hh).obj H))) :=
    Category.comp_id _
  refine Eq.trans (congrArg₂ (fun p q ↦ p ≫ q)
    (smallEtaleSetRestrictionAdjunction_unit_app B S hS h hh _) hcmp) ?_
  refine Eq.trans ?_ (CategoryTheory.Equivalence.conjugate_unit_app_functor
    (smallEtaleComparisonRestriction B S hS D).asEquivalence
    (smallEtaleComparisonRestriction B S hS A).asEquivalence
    (spacesEtaleSetRestriction B S hS h hh) (spacesSetBaseChange B S hS h)
    (spacesEtalePostcompSheafAdjunction B S hS (Type u) h hh).unit H)
  exact CategoryTheory.comp_congr_of_eq₅ _ _ _ _
    (smallEtaleDirectImage_map_counit_app B S hS h hh H)

/-! ### Composition on the small étale sites -/

/-- The restriction to the small étale site of the composition of the units on the sites of
algebraic spaces. -/
private theorem map_spacesEtalePostcompSheafAdjunction_unit_comp
    (H : Sheaf (SpacesEtale.topology B S hS C) (Type u)) :
    (smallEtaleComparisonRestriction B S hS C).map
          ((spacesEtalePostcompSheafAdjunction B S hS (Type u) g hg).unit.app H) ≫
        (smallEtaleComparisonRestriction B S hS C).map
          ((spacesSetBaseChange B S hS g).map
            ((spacesEtalePostcompSheafAdjunction B S hS (Type u) h hh).unit.app
              ((spacesEtaleSetRestriction B S hS g hg).obj H))) ≫
        (smallEtaleComparisonRestriction B S hS C).map
          ((spacesBaseChangePushforwardCompTypeU B S hS h g).hom.app
            ((spacesEtaleSetRestriction B S hS (h ≫ g) hhg).obj H)) =
      (smallEtaleComparisonRestriction B S hS C).map
        ((spacesEtalePostcompSheafAdjunction B S hS (Type u) (h ≫ g) hhg).unit.app H) :=
  ((CategoryTheory.Functor.map_comp _ _ _).trans
    (congrArg (fun m ↦ (smallEtaleComparisonRestriction B S hS C).map
        ((spacesEtalePostcompSheafAdjunction B S hS (Type u) g hg).unit.app H) ≫ m)
      (CategoryTheory.Functor.map_comp _ _ _))).symm.trans
    (congrArg (smallEtaleComparisonRestriction B S hS C).map
      (spacesEtalePostcompSheafAdjunction_unit_comp B S hS h g hh hg hhg H))

/-- The unit of restriction and direct image for $g ∘ h$ is the composite of the units for $g$ and
$h$ and the isomorphism of $g_*h_*$ with $(g ∘ h)_*$, at the restriction of a sheaf on the site of
algebraic spaces étale over $C$. -/
theorem smallEtaleSetRestrictionAdjunction_unit_comp_comparison
    (H : Sheaf (SpacesEtale.topology B S hS C) (Type u)) :
    (smallEtaleSetRestrictionAdjunction B S hS g hg).unit.app
          ((smallEtaleComparisonRestriction B S hS C).obj H) ≫
        (smallEtaleDirectImage B S hS g).map
          ((smallEtaleSetRestrictionAdjunction B S hS h hh).unit.app
            ((smallEtaleSetRestriction B S hS g hg).obj
              ((smallEtaleComparisonRestriction B S hS C).obj H))) ≫
        (smallToposMorphismTypeUComp B S hS h g).hom.app
          ((smallEtaleSetRestriction B S hS (h ≫ g) hhg).obj
            ((smallEtaleComparisonRestriction B S hS C).obj H)) =
      (smallEtaleSetRestrictionAdjunction B S hS (h ≫ g) hhg).unit.app
        ((smallEtaleComparisonRestriction B S hS C).obj H) := by
  refine (Iso.cancel_iso_hom_right _ _
    ((smallToposMorphismTypeUComparison B S hS (h ≫ g)).app
      ((spacesEtaleSetRestriction B S hS (h ≫ g) hhg).obj H))).mp ?_
  exact CategoryTheory.comp_eq_of_factorizations₅ (smallEtaleDirectImage B S hS g)
    (smallEtaleSetRestrictionAdjunction_unit_comparison B S hS (h ≫ g) hhg H)
    (smallToposMorphismTypeU_comp_comparison B S hS h g
      ((spacesEtaleSetRestriction B S hS (h ≫ g) hhg).obj H))
    (smallEtaleSetRestrictionAdjunction_unit_comparison B S hS h hh
      ((spacesEtaleSetRestriction B S hS g hg).obj H))
    ((smallToposMorphismTypeUComparison B S hS g).hom.naturality
      ((spacesEtalePostcompSheafAdjunction B S hS (Type u) h hh).unit.app
        ((spacesEtaleSetRestriction B S hS g hg).obj H)))
    (smallEtaleSetRestrictionAdjunction_unit_comparison B S hS g hg H)
    (map_spacesEtalePostcompSheafAdjunction_unit_comp B S hS h g hh hg hhg H)

/-- The unit of restriction and direct image for $g ∘ h$ is the unit of the composite adjunction. -/
theorem smallEtaleSetRestrictionAdjunction_unit_comp :
    (((smallEtaleSetRestrictionAdjunction B S hS g hg).comp
          (smallEtaleSetRestrictionAdjunction B S hS h hh)).ofNatIsoRight
        (smallToposMorphismTypeUComp B S hS h g)).unit =
      (smallEtaleSetRestrictionAdjunction B S hS (h ≫ g) hhg).unit :=
  NatTrans.ext_of_essSurj (smallEtaleComparisonRestriction B S hS C)
    (fun H ↦ (CategoryTheory.Adjunction.comp_ofNatIsoRight_unit_app _ _ _ _).trans
      (smallEtaleSetRestrictionAdjunction_unit_comp_comparison B S hS h g hh hg hhg H))

/-- The unit of restriction and direct image for $g ∘ h$ at a sheaf of sets `P` is the composite of
the units for $g$ and $h$ and the isomorphism of $g_*h_*$ with $(g ∘ h)_*$. -/
theorem smallEtaleSetRestrictionAdjunction_unit_comp_app
    (P : Sheaf (SmallEtale.topology B S hS C.1) (Type u)) :
    (smallEtaleSetRestrictionAdjunction B S hS g hg).unit.app P ≫
        (smallEtaleDirectImage B S hS g).map
          ((smallEtaleSetRestrictionAdjunction B S hS h hh).unit.app
            ((smallEtaleSetRestriction B S hS g hg).obj P)) ≫
        (smallToposMorphismTypeUComp B S hS h g).hom.app
          ((smallEtaleSetRestriction B S hS (h ≫ g) hhg).obj P) =
      (smallEtaleSetRestrictionAdjunction B S hS (h ≫ g) hhg).unit.app P :=
  (CategoryTheory.Adjunction.comp_ofNatIsoRight_unit_app _ _ _ P).symm.trans
    (CategoryTheory.NatTrans.congr_app
      (smallEtaleSetRestrictionAdjunction_unit_comp B S hS h g hh hg hhg) P)

end AlgebraicGeometry.Space

end
