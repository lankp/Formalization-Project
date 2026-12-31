/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Pushouts/DerivedPushoutEtaleBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisTag
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ExtensionByZero.DerivedBaseChange
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ExtensionByZero.ModuleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.DerivedPushforwardEtaleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedBaseChangeUnderived
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackEtale
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackTensorComp
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.Morphisms.PseudoCoherent.DerivedPullbackCompositionAgree
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedDerivedPullbackQuasicoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BaseChangeAffineBaseCoherence
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Preliminaries.Categories.Adjunction.BaseChangeSquare
public import Preliminaries.Categories.Adjunction.BaseChangeSquareMates
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Preliminaries.CohomologyOnSites.DerivedPullback.CompositionOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedPullback.PullbackTensorComplex
public import Preliminaries.CohomologyOnSites.DerivedPushforward.DerivedAdjunctionOfToposHom
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.ModulesOnSites.Sheaf.BilinearValueFormulas
public import Preliminaries.ModulesOnSites.Sheaf.ExtendScalarsTensorUnit
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensor
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModulesCompIso
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.SitesAndSheaves.Simplicial.AbelianLowerShriek.Exact
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# The derived direct image commutes with étale base change

Let `f : X ⟶ Y` be a morphism of algebraic spaces and `g : Y' ⟶ Y` an étale morphism, with base
changes `f'` and `g'`. The base change map `Lg^* Rf_* K ⟶ Rf'_* L(g')^* K` is an isomorphism. For a
K-injective complex `I` the complex `(g')^* I` is K-injective, so the map is the base change map of
modules `g^* f_* I ⟶ f'_* (g')^* I`.

## Main results

* `AlgebraicGeometry.Space.isIso_smallEtaleDerivedModuleBaseChangeMap`: the theorem.
* `AlgebraicGeometry.RingedToposHom.isIso_derivedBaseChange_of_isIso_compositionSquare`: a criterion
  for squares of ringed topoi.

## Implementation notes

The argument is carried out for morphisms of ringed topoi. On small étale topoi the comparison of
the functors on complexes unfolds the pullback of modules, which is slow.

## References

* [Stacks Project, Tag 08GE](https://stacks.math.columbia.edu/tag/08GE)
* [Stacks Project, Tag 03LX](https://stacks.math.columbia.edu/tag/03LX)
* [Stacks Project, Tag 08FI](https://stacks.math.columbia.edu/tag/08FI)
* [Stacks Project, Tag 07A7](https://stacks.math.columbia.edu/tag/07A7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.CategoryTheory.BaseChange

universe v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈

variable {KY : Type u₁} {KX : Type u₂} {KY' : Type u₃} {KX' : Type u₄}
  {DY : Type u₅} {DX : Type u₆} {DY' : Type u₇} {DX' : Type u₈}
  {_ : Category.{v₁} KY} {_ : Category.{v₂} KX} {_ : Category.{v₃} KY'} {_ : Category.{v₄} KX'}
  {_ : Category.{v₅} DY} {_ : Category.{v₆} DX} {_ : Category.{v₇} DY'} {_ : Category.{v₈} DX'}
  {QY : KY ⥤ DY} {QX : KX ⥤ DX} {QY' : KY' ⥤ DY'} {QX' : KX' ⥤ DX'}
  {pf : KY ⥤ KX} {qf : KX ⥤ KY} {pf' : KY' ⥤ KX'} {qf' : KX' ⥤ KY'}
  {pg : KY ⥤ KY'} {pg' : KX ⥤ KX'}
  {Lf : DY ⥤ DX} {Rf : DX ⥤ DY} {Lf' : DY' ⥤ DX'} {Rf' : DX' ⥤ DY'}
  {Lg : DY ⥤ DY'} {Lg' : DX ⥤ DX'} {Lc : DY ⥤ DX'}

/-- Let a square of adjunctions of derived functors lie over a square of adjunctions of functors,
with comparison maps that are compatible with the counits and with the squares. Then the base change
map of the derived square at the image of an object is given by the base change map of the other
square. -/
theorem map_fac_of_counit_fac (adjUf : pf ⊣ qf) (adjUf' : pf' ⊣ qf')
    (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf') (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc)
    (cf : QY ⋙ Lf ⟶ pf ⋙ QX) (cf' : QY' ⋙ Lf' ⟶ pf' ⋙ QX')
    (cg : QY ⋙ Lg ⟶ pg ⋙ QY') (cg' : QX ⋙ Lg' ⟶ pg' ⋙ QX')
    (uf : qf ⋙ QY ⟶ QX ⋙ Rf) (uf' : qf' ⋙ QY' ⟶ QX' ⋙ Rf')
    (hf : ∀ I, Lf.map (uf.app I) ≫ adjf.counit.app (QX.obj I) =
      cf.app (qf.obj I) ≫ QX.map (adjUf.counit.app I))
    (hf' : ∀ J, Lf'.map (uf'.app J) ≫ adjf'.counit.app (QX'.obj J) =
      cf'.app (qf'.obj J) ≫ QX'.map (adjUf'.counit.app J))
    (I : KX) (m : pf'.obj (pg.obj (qf.obj I)) ⟶ pg'.obj (pf.obj (qf.obj I)))
    (hsq : eg.hom.app (QY.obj (qf.obj I)) ≫ ef.inv.app (QY.obj (qf.obj I)) ≫
        Lg'.map (cf.app (qf.obj I)) ≫ cg'.app (pf.obj (qf.obj I)) =
      Lf'.map (cg.app (qf.obj I)) ≫ cf'.app (pg.obj (qf.obj I)) ≫ QX'.map m)
    (t : pg.obj (qf.obj I) ⟶ qf'.obj (pg'.obj I))
    (ht : pf'.map t ≫ adjUf'.counit.app (pg'.obj I) = m ≫ pg'.map (adjUf.counit.app I)) :
    Lg.map (uf.app I) ≫ map adjf adjf' eg ef (QX.obj I) ≫ Rf'.map (cg'.app I) =
      cg.app (qf.obj I) ≫ QY'.map t ≫ uf'.app (pg'.obj I) := by
  apply (adjf'.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  have h1 := homEquiv_symm_map adjf adjf' eg ef (QX.obj I)
  rw [Adjunction.homEquiv_counit] at h1
  have h2 : Lf'.map (Rf'.map (cg'.app I)) ≫ adjf'.counit.app (QX'.obj (pg'.obj I)) =
      adjf'.counit.app (Lg'.obj (QX.obj I)) ≫ cg'.app I :=
    adjf'.counit_naturality (cg'.app I)
  have h3 := (eg.hom ≫ ef.inv).naturality (uf.app I)
  have h5 := cg'.naturality (adjUf.counit.app I)
  have h6 := cf'.naturality t
  simp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj, NatTrans.comp_app,
    Category.assoc] at h3 h5 h6
  simp only [Functor.map_comp, Category.assoc, Functor.comp_obj]
  rw [h2, reassoc_of% h1, reassoc_of% h3, ← Functor.map_comp_assoc, hf I, Functor.map_comp,
    Category.assoc, h5, reassoc_of% hsq, hf', reassoc_of% h6, ← QX'.map_comp (pf'.map t), ht,
    QX'.map_comp]

/-- Three commutative squares, for two composites and an isomorphism between them, give one for the
composite of the first, the second and the inverse of the third. -/
theorem comp_comp_eq_of_comparisons {D : Type u₁} {K : Type u₂} {_ : Category.{v₁} D}
    {_ : Category.{v₂} K} (Q : K ⥤ D) {P M₁ N₁ P' M₂ N₂ U V : D} {k₀ k₁ k₂ k₃ : K}
    {a₁ : P ⟶ M₁} {a₂ : M₁ ⟶ N₁} {b₁ : P' ⟶ M₂} {b₂ : M₂ ⟶ N₂} {b₁' : M₂ ⟶ P'}
    {b₂' : N₂ ⟶ M₂} {γ : N₁ ⟶ N₂} {c₁ : N₁ ⟶ Q.obj k₁} {c₂ : N₂ ⟶ Q.obj k₂} {L₁ : P ⟶ U}
    {L₂ : U ⟶ Q.obj k₀} {R₁ : P' ⟶ V} {R₂ : V ⟶ Q.obj k₃} {μ₁ : k₀ ⟶ k₁} {ν : k₁ ⟶ k₂}
    {μ₂ : k₃ ⟶ k₂} {μ₂' : k₂ ⟶ k₃}
    (hA : a₁ ≫ a₂ ≫ c₁ = L₁ ≫ L₂ ≫ Q.map μ₁)
    (hB : b₁ ≫ b₂ ≫ c₂ = R₁ ≫ R₂ ≫ Q.map μ₂)
    (hC : γ ≫ c₂ = c₁ ≫ Q.map ν) (hb₁ : b₁' ≫ b₁ = 𝟙 _) (hb₂ : b₂' ≫ b₂ = 𝟙 _)
    (hμ : μ₂ ≫ μ₂' = 𝟙 _) :
    (a₁ ≫ a₂) ≫ (γ ≫ b₂' ≫ b₁') ≫ R₁ ≫ R₂ = L₁ ≫ L₂ ≫ Q.map (μ₁ ≫ ν ≫ μ₂') := by
  have hB' : b₂' ≫ b₁' ≫ R₁ ≫ R₂ = c₂ ≫ Q.map μ₂' := by
    have h : R₁ ≫ R₂ = b₁ ≫ b₂ ≫ c₂ ≫ Q.map μ₂' := by
      rw [reassoc_of% hB, ← Q.map_comp, hμ, Q.map_id, Category.comp_id]
    rw [h, reassoc_of% hb₁, reassoc_of% hb₂]
  simp only [Category.assoc, Q.map_comp]
  rw [hB', reassoc_of% hC, reassoc_of% hA]

/-- A morphism `x` with `a ≫ x ≫ b = c` for isomorphisms `a`, `b`, `c` is an isomorphism. -/
theorem isIso_of_comp_comp_eq {C : Type u₁} {_ : Category.{v₁} C} {A B C' D : C} {a : A ⟶ B}
    {x : B ⟶ C'} {b : C' ⟶ D} {c : A ⟶ D} (h : a ≫ x ≫ b = c) [IsIso a] [IsIso b] [IsIso c] :
    IsIso x := by
  have : x = inv a ≫ c ≫ inv b := by
    rw [← h]
    simp
  rw [this]
  infer_instance

end DCAG.CategoryTheory.BaseChange

namespace AlgebraicGeometry.RingedToposHom

open DCAG.Cohomology.DerivedPullbackOfToposHom
open DCAG.Cohomology.DerivedPullbackCompositionOfToposHom
open DCAG.Cohomology.DerivedPushforward (derivedPushforward pushforwardOnHomotopy
  pushforwardMapHomotopy pullbackMapHomotopy pullbackAdjPushforwardMapHomotopy moduleQuasiIso)

universe v u w

attribute [local instance] hasLeftDerivedFunctor_pullbackOnHomotopy

variable {X' X Y' Y : RingedTopos.{v, u, w}}
  [X'.J.HasSheafCompose (forget RingCat.{w})] [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y'.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w})]
  [X'.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y'.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X'.J.HasSheafCompose (forget AddCommGrpCat.{w})] [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y'.J.HasSheafCompose (forget AddCommGrpCat.{w})] [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasSheafify X'.J AddCommGrpCat.{w}] [X'.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify Y'.J AddCommGrpCat.{w}] [Y'.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify Y.J AddCommGrpCat.{w}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify X'.J (Type w)] [HasSheafify X.J (Type w)]
  [HasSheafify Y'.J (Type w)] [HasSheafify Y.J (Type w)]
  [IsGrothendieckAbelian.{w} (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X'.O))]
  [IsGrothendieckAbelian.{w} (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))]
  {f : RingedToposHom X Y} {g : RingedToposHom Y' Y} {f' : RingedToposHom X' Y'}
  {g' : RingedToposHom X' X} {h₁ h₂ : RingedToposHom X' Y}

/-- The base change map `g^* f_* I ⟶ f'_* (g')^* I` of a square of pullbacks of modules, for a
complex `I`. -/
def moduleSquareBaseChangeComplex
    (m : g.toModulesHom.pullbackModules ⋙ f'.toModulesHom.pullbackModules ⟶
      f.toModulesHom.pullbackModules ⋙ g'.toModulesHom.pullbackModules)
    (I : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    (g.toModulesHom.pullbackModules.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((pushforwardModules f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ⟶
      ((pushforwardModules f').mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((g'.toModulesHom.pullbackModules.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) where
  f n := (mateEquiv (pullbackAdjPushforwardModules f) (pullbackAdjPushforwardModules f')
    (TwoSquare.mk _ _ _ _ m)).app (I.X n)
  comm' i j _ := ((mateEquiv (pullbackAdjPushforwardModules f) (pullbackAdjPushforwardModules f')
    (TwoSquare.mk _ _ _ _ m)).naturality (I.d i j)).symm

omit [HasSheafify Y.J AddCommGrpCat.{w}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify X'.J (Type w)] [HasSheafify X.J (Type w)]
  [HasSheafify Y'.J (Type w)] [HasSheafify Y.J (Type w)]
  [IsGrothendieckAbelian.{w} (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X'.O))]
  [IsGrothendieckAbelian.{w} (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))] in
/-- The base change map of a complex is in degree `n` that of its `n`-th term. -/
@[simp]
theorem moduleSquareBaseChangeComplex_f
    (m : g.toModulesHom.pullbackModules ⋙ f'.toModulesHom.pullbackModules ⟶
      f.toModulesHom.pullbackModules ⋙ g'.toModulesHom.pullbackModules)
    (I : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (n : ℤ) :
    (moduleSquareBaseChangeComplex m I).f n =
      (mateEquiv (pullbackAdjPushforwardModules f) (pullbackAdjPushforwardModules f')
        (TwoSquare.mk _ _ _ _ m)).app (I.X n) :=
  rfl

/-- The isomorphism of a square of pullbacks of modules, for a complex. -/
def moduleSquareComplex
    (m : g.toModulesHom.pullbackModules ⋙ f'.toModulesHom.pullbackModules ⟶
      f.toModulesHom.pullbackModules ⋙ g'.toModulesHom.pullbackModules)
    (P : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) ℤ) :
    (f'.toModulesHom.pullbackModules.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((g.toModulesHom.pullbackModules.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ⟶
      (g'.toModulesHom.pullbackModules.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((f.toModulesHom.pullbackModules.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) where
  f n := m.app (P.X n)
  comm' i j _ := (m.naturality (P.d i j)).symm

omit [HasSheafify Y.J AddCommGrpCat.{w}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify X'.J (Type w)] [HasSheafify X.J (Type w)]
  [HasSheafify Y'.J (Type w)] [HasSheafify Y.J (Type w)]
  [IsGrothendieckAbelian.{w} (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X'.O))]
  [IsGrothendieckAbelian.{w} (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))] in
/-- The isomorphism of a square of pullbacks at a complex is in degree `n` that at its `n`-th term.
-/
@[simp]
theorem moduleSquareComplex_f
    (m : g.toModulesHom.pullbackModules ⋙ f'.toModulesHom.pullbackModules ⟶
      f.toModulesHom.pullbackModules ⋙ g'.toModulesHom.pullbackModules)
    (P : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) ℤ)
    (n : ℤ) : (moduleSquareComplex m P).f n = m.app (P.X n) :=
  rfl

omit [HasSheafify Y.J AddCommGrpCat.{w}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify X'.J (Type w)] [HasSheafify X.J (Type w)]
  [HasSheafify Y'.J (Type w)] [HasSheafify Y.J (Type w)]
  [IsGrothendieckAbelian.{w} (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X'.O))]
  [IsGrothendieckAbelian.{w} (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))] in
/-- The base change map of a complex is adjoint to the isomorphism of the square followed by
`(g')^*` of the counit `f^* f_* I ⟶ I`. -/
theorem moduleSquareBaseChangeComplex_comp_counit
    (m : g.toModulesHom.pullbackModules ⋙ f'.toModulesHom.pullbackModules ⟶
      f.toModulesHom.pullbackModules ⋙ g'.toModulesHom.pullbackModules)
    (I : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    (f'.toModulesHom.pullbackModules.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (moduleSquareBaseChangeComplex m I) ≫
      (NatTrans.mapHomologicalComplex (pullbackAdjPushforwardModules f').counit
        (ComplexShape.up ℤ)).app
          ((g'.toModulesHom.pullbackModules.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) =
      moduleSquareComplex m
          (((pushforwardModules f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≫
        (g'.toModulesHom.pullbackModules.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((NatTrans.mapHomologicalComplex (pullbackAdjPushforwardModules f).counit
            (ComplexShape.up ℤ)).app I) := by
  ext n : 1
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    NatTrans.mapHomologicalComplex_app_f, moduleSquareBaseChangeComplex_f, moduleSquareComplex_f]
  exact mateEquiv_counit _ _ _ (I.X n)

omit [HasSheafify Y.J AddCommGrpCat.{w}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify X'.J (Type w)] [HasSheafify X.J (Type w)]
  [HasSheafify Y'.J (Type w)] [HasSheafify Y.J (Type w)]
  [IsGrothendieckAbelian.{w} (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X'.O))]
  [IsGrothendieckAbelian.{w} (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))] in
/-- If the base change map of modules is an isomorphism, then so is the one of every complex. -/
theorem isIso_moduleSquareBaseChangeComplex
    (m : g.toModulesHom.pullbackModules ⋙ f'.toModulesHom.pullbackModules ⟶
      f.toModulesHom.pullbackModules ⋙ g'.toModulesHom.pullbackModules)
    (hb : IsIso (mateEquiv (pullbackAdjPushforwardModules f) (pullbackAdjPushforwardModules f')
      (TwoSquare.mk _ _ _ _ m)))
    (I : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    IsIso (moduleSquareBaseChangeComplex m I) := by
  have hn (n : ℤ) : IsIso ((moduleSquareBaseChangeComplex m I).f n) := by
    rw [moduleSquareBaseChangeComplex_f]
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

omit [HasSheafify Y.J AddCommGrpCat.{w}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify X'.J (Type w)] [HasSheafify X.J (Type w)]
  [HasSheafify Y'.J (Type w)] [HasSheafify Y.J (Type w)]
  [IsGrothendieckAbelian.{w} (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X'.O))]
  [IsGrothendieckAbelian.{w} (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))] in
/-- The isomorphism of the square on homotopy categories is at a complex the class of
`moduleSquareComplex`. -/
theorem compositionSquareHomotopy_app_quotient
    (e₁ : (g.comp f').toModulesHom.pullbackModules ≅ h₁.toModulesHom.pullbackModules)
    (e₂ : (f.comp g').toModulesHom.pullbackModules ≅ h₂.toModulesHom.pullbackModules)
    (ν : h₁.toModulesHom.pullbackModules ≅ h₂.toModulesHom.pullbackModules)
    (I : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    (pullbackMapHomotopyCompIso f' g ≪≫
        DCAG.Homology.mapHomotopyCategoryIso e₁ (ComplexShape.up ℤ)).hom.app
          ((pushforwardMapHomotopy f).obj
            ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) ≫
      (DCAG.Homology.mapHomotopyCategoryIso ν (ComplexShape.up ℤ)).hom.app
          ((pushforwardMapHomotopy f).obj
            ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) ≫
      (pullbackMapHomotopyCompIso g' f ≪≫
        DCAG.Homology.mapHomotopyCategoryIso e₂ (ComplexShape.up ℤ)).inv.app
          ((pushforwardMapHomotopy f).obj
            ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) =
    (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map
      (moduleSquareComplex (((pullbackModulesCompIso f' g).symm ≪≫ e₁).hom ≫ ν.hom ≫
        ((pullbackModulesCompIso g' f).symm ≪≫ e₂).inv)
          (((pushforwardModules f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) :=
  rfl

omit [HasSheafify Y.J AddCommGrpCat.{w}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify X.J (Type w)] [HasSheafify Y.J (Type w)]
  [IsGrothendieckAbelian.{w} (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))] in
/-- The counit of `f^* ⊣ f_*` on homotopy categories is at a complex the class of the counit. -/
theorem counit_pullbackAdjPushforwardMapHomotopy_app_quotient
    (I : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    (pullbackAdjPushforwardMapHomotopy f).counit.app
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I) =
      (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map
        ((NatTrans.mapHomologicalComplex (pullbackAdjPushforwardModules f).counit
          (ComplexShape.up ℤ)).app I) := by
  unfold pullbackAdjPushforwardMapHomotopy
  rfl

omit [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify Y'.J AddCommGrpCat.{w}] [Y'.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify X'.J (Type w)] [HasSheafify X.J (Type w)] [HasSheafify Y'.J (Type w)]
  [IsGrothendieckAbelian.{w} (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X'.O))]
  [IsGrothendieckAbelian.{w} (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))] in
/-- The counit of `(f')^* ⊣ f'_*` on homotopy categories is at `(g')^* I` the class of the counit.
-/
theorem counit_pullbackAdjPushforwardMapHomotopy_app_pullbackMapHomotopy_quotient
    (I : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    (pullbackAdjPushforwardMapHomotopy f').counit.app
        ((pullbackMapHomotopy g').obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) =
      (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map
        ((NatTrans.mapHomologicalComplex (pullbackAdjPushforwardModules f').counit
          (ComplexShape.up ℤ)).app
            ((g'.toModulesHom.pullbackModules.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) :=
  counit_pullbackAdjPushforwardMapHomotopy_app_quotient (f := f') _

omit [HasSheafify Y.J AddCommGrpCat.{w}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify X'.J (Type w)] [HasSheafify X.J (Type w)]
  [HasSheafify Y'.J (Type w)] [HasSheafify Y.J (Type w)]
  [IsGrothendieckAbelian.{w} (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X'.O))]
  [IsGrothendieckAbelian.{w} (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))] in
/-- On homotopy categories the base change map of a complex is adjoint to the isomorphism of the
square followed by `(g')^*` of the counit. -/
theorem moduleSquareBaseChangeComplex_quotient_comp_counit
    (e₁ : (g.comp f').toModulesHom.pullbackModules ≅ h₁.toModulesHom.pullbackModules)
    (e₂ : (f.comp g').toModulesHom.pullbackModules ≅ h₂.toModulesHom.pullbackModules)
    (ν : h₁.toModulesHom.pullbackModules ≅ h₂.toModulesHom.pullbackModules)
    (I : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    (pullbackMapHomotopy f').map ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map
        (moduleSquareBaseChangeComplex (((pullbackModulesCompIso f' g).symm ≪≫ e₁).hom ≫ ν.hom ≫
          ((pullbackModulesCompIso g' f).symm ≪≫ e₂).inv) I)) ≫
      (pullbackAdjPushforwardMapHomotopy f').counit.app
        ((pullbackMapHomotopy g').obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) =
    ((pullbackMapHomotopyCompIso f' g ≪≫
        DCAG.Homology.mapHomotopyCategoryIso e₁ (ComplexShape.up ℤ)).hom.app
          ((pushforwardMapHomotopy f).obj
            ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) ≫
      (DCAG.Homology.mapHomotopyCategoryIso ν (ComplexShape.up ℤ)).hom.app
          ((pushforwardMapHomotopy f).obj
            ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) ≫
      (pullbackMapHomotopyCompIso g' f ≪≫
        DCAG.Homology.mapHomotopyCategoryIso e₂ (ComplexShape.up ℤ)).inv.app
          ((pushforwardMapHomotopy f).obj
            ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I))) ≫
      (pullbackMapHomotopy g').map ((pullbackAdjPushforwardMapHomotopy f).counit.app
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) := by
  rw [counit_pullbackAdjPushforwardMapHomotopy_app_pullbackMapHomotopy_quotient,
    counit_pullbackAdjPushforwardMapHomotopy_app_quotient,
    compositionSquareHomotopy_app_quotient]
  simp only [Functor.mapHomotopyCategory_map]
  exact congrArg _ (moduleSquareBaseChangeComplex_comp_counit _ I)

omit [IsGrothendieckAbelian.{w} (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X'.O))]
  [IsGrothendieckAbelian.{w} (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))] in
/-- The isomorphism of the square of derived pullbacks is compatible with that of the square of
pullbacks along the maps `Lf^* K ⟶ f^* K`. -/
theorem compositionSquare_comparison
    (e₁ : (g.comp f').toModulesHom.pullbackModules ≅ h₁.toModulesHom.pullbackModules)
    (e₂ : (f.comp g').toModulesHom.pullbackModules ≅ h₂.toModulesHom.pullbackModules)
    (ν : h₁.toModulesHom.pullbackModules ≅ h₂.toModulesHom.pullbackModules)
    (C : derivedPullback h₂ ≅ derivedPullback h₁)
    (hC :
      letI := HasDerivedCategory.standard
        (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X'.O))
      letI := HasDerivedCategory.standard
        (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
      ∀ K, C.inv.app (DerivedCategory.Qh.obj K) ≫ (derivedPullbackComparison h₂).app K =
        (derivedPullbackComparison h₁).app K ≫
          DerivedCategory.Qh.map ((DCAG.Homology.mapHomotopyCategoryIso ν
            (ComplexShape.up ℤ)).hom.app K))
    (K : HomotopyCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
      (ComplexShape.up ℤ)) :
    letI := HasDerivedCategory.standard
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X'.O))
    letI := HasDerivedCategory.standard
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    letI := HasDerivedCategory.standard
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y'.O))
    letI := HasDerivedCategory.standard
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
    (derivedPullbackCompIso f' g ≪≫ derivedPullbackIsoOfPullbackModulesIso e₁).hom.app
        (DerivedCategory.Qh.obj K) ≫
      ((derivedPullbackCompIso g' f ≪≫ derivedPullbackIsoOfPullbackModulesIso e₂) ≪≫ C).inv.app
        (DerivedCategory.Qh.obj K) ≫
      (derivedPullback g').map ((derivedPullbackComparison f).app K) ≫
      (derivedPullbackComparison g').app ((pullbackMapHomotopy f).obj K) =
    (derivedPullback f').map ((derivedPullbackComparison g).app K) ≫
      (derivedPullbackComparison f').app ((pullbackMapHomotopy g).obj K) ≫
      DerivedCategory.Qh.map ((pullbackMapHomotopyCompIso f' g ≪≫
          DCAG.Homology.mapHomotopyCategoryIso e₁ (ComplexShape.up ℤ)).hom.app K ≫
        (DCAG.Homology.mapHomotopyCategoryIso ν (ComplexShape.up ℤ)).hom.app K ≫
        (pullbackMapHomotopyCompIso g' f ≪≫
          DCAG.Homology.mapHomotopyCategoryIso e₂ (ComplexShape.up ℤ)).inv.app K) := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X'.O))
  let := HasDerivedCategory.standard
    (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
  let := HasDerivedCategory.standard
    (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y'.O))
  let := HasDerivedCategory.standard
    (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
  have hA := derivedPullbackCompComparison_app_comp_isoOfPullbackModulesIso_comparison_app f' g e₁ K
  have hB := derivedPullbackCompComparison_app_comp_isoOfPullbackModulesIso_comparison_app g' f e₂ K
  exact DCAG.CategoryTheory.BaseChange.comp_comp_eq_of_comparisons DerivedCategory.Qh hA hB
    (hC K) (Iso.inv_hom_id_app (derivedPullbackCompIso g' f) _) (Iso.inv_hom_id_app _ _)
    (Iso.hom_inv_id_app _ _)

/-- For a complex `I` the derived base change map, composed with `Lg^* f_* I ⟶ Lg^* Rf_* I` and
`L(g')^* I ⟶ (g')^* I`, is the map given by the base change map `g^* f_* I ⟶ f'_* (g')^* I`. -/
theorem compositionSquare_baseChange_fac
    (e₁ : (g.comp f').toModulesHom.pullbackModules ≅ h₁.toModulesHom.pullbackModules)
    (e₂ : (f.comp g').toModulesHom.pullbackModules ≅ h₂.toModulesHom.pullbackModules)
    (ν : h₁.toModulesHom.pullbackModules ≅ h₂.toModulesHom.pullbackModules)
    (C : derivedPullback h₂ ≅ derivedPullback h₁)
    (hC :
      letI := HasDerivedCategory.standard
        (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X'.O))
      letI := HasDerivedCategory.standard
        (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
      ∀ K, C.inv.app (DerivedCategory.Qh.obj K) ≫ (derivedPullbackComparison h₂).app K =
        (derivedPullbackComparison h₁).app K ≫
          DerivedCategory.Qh.map ((DCAG.Homology.mapHomotopyCategoryIso ν
            (ComplexShape.up ℤ)).hom.app K))
    (I : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    letI := HasDerivedCategory.standard
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X'.O))
    letI := HasDerivedCategory.standard
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    letI := HasDerivedCategory.standard
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y'.O))
    letI := HasDerivedCategory.standard
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
    (derivedPullback g).map (((pushforwardOnHomotopy f).totalRightDerivedUnit
        DerivedCategory.Qh (moduleQuasiIso X)).app
          ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) ≫
      DCAG.CategoryTheory.BaseChange.map (derivedAdjunction f) (derivedAdjunction f')
        (derivedPullbackCompIso f' g ≪≫ derivedPullbackIsoOfPullbackModulesIso e₁)
        ((derivedPullbackCompIso g' f ≪≫ derivedPullbackIsoOfPullbackModulesIso e₂) ≪≫ C)
        (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) ≫
      (derivedPushforward f').map ((derivedPullbackComparison g').app
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) =
    (derivedPullbackComparison g).app ((pushforwardMapHomotopy f).obj
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) ≫
      DerivedCategory.Qh.map ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map
        (moduleSquareBaseChangeComplex (((pullbackModulesCompIso f' g).symm ≪≫ e₁).hom ≫ ν.hom ≫
          ((pullbackModulesCompIso g' f).symm ≪≫ e₂).inv) I)) ≫
      ((pushforwardOnHomotopy f').totalRightDerivedUnit DerivedCategory.Qh
        (moduleQuasiIso X')).app ((pullbackMapHomotopy g').obj
          ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X'.O))
  let := HasDerivedCategory.standard
    (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
  let := HasDerivedCategory.standard
    (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y'.O))
  let := HasDerivedCategory.standard
    (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
  exact DCAG.CategoryTheory.BaseChange.map_fac_of_counit_fac
    (pullbackAdjPushforwardMapHomotopy f) (pullbackAdjPushforwardMapHomotopy f')
    (derivedAdjunction f) (derivedAdjunction f')
    (derivedPullbackCompIso f' g ≪≫ derivedPullbackIsoOfPullbackModulesIso e₁)
    ((derivedPullbackCompIso g' f ≪≫ derivedPullbackIsoOfPullbackModulesIso e₂) ≪≫ C)
    (derivedPullbackComparison f) (derivedPullbackComparison f')
    (derivedPullbackComparison g) (derivedPullbackComparison g')
    ((pushforwardOnHomotopy f).totalRightDerivedUnit DerivedCategory.Qh (moduleQuasiIso X))
    ((pushforwardOnHomotopy f').totalRightDerivedUnit DerivedCategory.Qh (moduleQuasiIso X'))
    (derivedAdjunction_counit_fac f) (derivedAdjunction_counit_fac f')
    ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I) _
    (compositionSquare_comparison e₁ e₂ ν C hC _)
    ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map (moduleSquareBaseChangeComplex
      (((pullbackModulesCompIso f' g).symm ≪≫ e₁).hom ≫ ν.hom ≫
        ((pullbackModulesCompIso g' f).symm ≪≫ e₂).inv) I))
    (moduleSquareBaseChangeComplex_quotient_comp_counit e₁ e₂ ν I)

/-- If the pullback `g^*` of modules is exact, then the map `Lg^* K ⟶ g^* K` is an isomorphism for
every complex `K`. -/
private theorem isIso_derivedPullbackComparison_app_of_preservesFiniteLimits
    [PreservesFiniteLimits g.toModulesHom.pullbackModules]
    (K : HomotopyCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
      (ComplexShape.up ℤ)) :
    letI := HasDerivedCategory.standard
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y'.O))
    letI := HasDerivedCategory.standard
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
    IsIso ((derivedPullbackComparison g).app K) := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y'.O))
  let := HasDerivedCategory.standard
    (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
  exact isIso_derivedPullbackComparison_app g ⊤ hasResolutions_top
    (pullbackInvertsQuasiIso_top g) K trivial

/-- Let `g^*` and `(g')^*` be exact, let the base change map of modules `g^* f_* ⟶ f'_* (g')^*` be
an isomorphism, and let `I` and `(g')^* I` be K-injective. Then the base change map `Lg^* Rf_* I ⟶
Rf'_* L(g')^* I` is an isomorphism. -/
theorem isIso_derivedBaseChange_of_isKInjective
    [PreservesFiniteLimits g.toModulesHom.pullbackModules]
    [PreservesFiniteLimits g'.toModulesHom.pullbackModules]
    (e₁ : (g.comp f').toModulesHom.pullbackModules ≅ h₁.toModulesHom.pullbackModules)
    (e₂ : (f.comp g').toModulesHom.pullbackModules ≅ h₂.toModulesHom.pullbackModules)
    (ν : h₁.toModulesHom.pullbackModules ≅ h₂.toModulesHom.pullbackModules)
    (C : derivedPullback h₂ ≅ derivedPullback h₁)
    (hC :
      letI := HasDerivedCategory.standard
        (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X'.O))
      letI := HasDerivedCategory.standard
        (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
      ∀ K, C.inv.app (DerivedCategory.Qh.obj K) ≫ (derivedPullbackComparison h₂).app K =
        (derivedPullbackComparison h₁).app K ≫
          DerivedCategory.Qh.map ((DCAG.Homology.mapHomotopyCategoryIso ν
            (ComplexShape.up ℤ)).hom.app K))
    (hb : IsIso (mateEquiv (pullbackAdjPushforwardModules f) (pullbackAdjPushforwardModules f')
      (TwoSquare.mk _ _ _ _ (((pullbackModulesCompIso f' g).symm ≪≫ e₁).hom ≫ ν.hom ≫
        ((pullbackModulesCompIso g' f).symm ≪≫ e₂).inv))))
    (I : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (hI : I.IsKInjective)
    (hI' : CochainComplex.IsKInjective
      ((g'.toModulesHom.pullbackModules.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) :
    letI := HasDerivedCategory.standard
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    IsIso (DCAG.CategoryTheory.BaseChange.map (derivedAdjunction f) (derivedAdjunction f')
      (derivedPullbackCompIso f' g ≪≫ derivedPullbackIsoOfPullbackModulesIso e₁)
      ((derivedPullbackCompIso g' f ≪≫ derivedPullbackIsoOfPullbackModulesIso e₂) ≪≫ C)
      (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I))) := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X'.O))
  let := HasDerivedCategory.standard
    (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
  let := HasDerivedCategory.standard
    (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y'.O))
  let := HasDerivedCategory.standard
    (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
  have hfac := compositionSquare_baseChange_fac e₁ e₂ ν C hC I
  have h1 : IsIso (((pushforwardOnHomotopy f).totalRightDerivedUnit DerivedCategory.Qh
      (moduleQuasiIso X)).app ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) :=
    DCAG.Cohomology.UnboundedComplexes.isIso_app_of_isKInjective _ _ _ _ I hI
  have h2 : IsIso ((derivedPullbackComparison g').app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) :=
    isIso_derivedPullbackComparison_app_of_preservesFiniteLimits _
  have h3 : IsIso ((derivedPullbackComparison g).app ((pushforwardMapHomotopy f).obj
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I))) :=
    isIso_derivedPullbackComparison_app_of_preservesFiniteLimits _
  have := isIso_moduleSquareBaseChangeComplex _ hb I
  have h4 : IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map
      (moduleSquareBaseChangeComplex (((pullbackModulesCompIso f' g).symm ≪≫ e₁).hom ≫ ν.hom ≫
        ((pullbackModulesCompIso g' f).symm ≪≫ e₂).inv) I))) :=
    Functor.map_isIso _ _
  have h5 : IsIso (((pushforwardOnHomotopy f').totalRightDerivedUnit DerivedCategory.Qh
      (moduleQuasiIso X')).app ((pullbackMapHomotopy g').obj
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I))) :=
    DCAG.Cohomology.UnboundedComplexes.isIso_app_of_isKInjective _ _ _ _ _ hI'
  exact @DCAG.CategoryTheory.BaseChange.isIso_of_comp_comp_eq _ _ _ _ _ _ _ _ _ _ hfac
    (Functor.map_isIso _ _) (Functor.map_isIso _ _)
    (@IsIso.comp_isIso _ _ _ _ _ _ _ h3 (@IsIso.comp_isIso _ _ _ _ _ _ _ h4 h5))

/-- Consider a commutative square of ringed topoi such that `g^*` and `(g')^*` are exact, `(g')^*`
preserves K-injective complexes and the base change map of modules `g^* f_* ⟶ f'_* (g')^*` is an
isomorphism. Then the base change map `Lg^* Rf_* K ⟶ Rf'_* L(g')^* K` is an isomorphism for every
`K`. -/
theorem isIso_derivedBaseChange_of_isIso_compositionSquare
    [PreservesFiniteLimits g.toModulesHom.pullbackModules]
    [PreservesFiniteLimits g'.toModulesHom.pullbackModules]
    (hK : ∀ I : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ,
      I.IsKInjective → CochainComplex.IsKInjective
        ((g'.toModulesHom.pullbackModules.mapHomologicalComplex (ComplexShape.up ℤ)).obj I))
    (e₁ : (g.comp f').toModulesHom.pullbackModules ≅ h₁.toModulesHom.pullbackModules)
    (e₂ : (f.comp g').toModulesHom.pullbackModules ≅ h₂.toModulesHom.pullbackModules)
    (hh : h₂ = h₁)
    (hb : IsIso (mateEquiv (pullbackAdjPushforwardModules f) (pullbackAdjPushforwardModules f')
      (TwoSquare.mk _ _ _ _ (((pullbackModulesCompIso f' g).symm ≪≫ e₁).hom ≫
        (eqToIso (congrArg (fun φ : RingedToposHom X' Y ↦ φ.toModulesHom.pullbackModules)
          hh.symm)).hom ≫ ((pullbackModulesCompIso g' f).symm ≪≫ e₂).inv))))
    (K :
      letI := HasDerivedCategory.standard
        (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
      DerivedCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))) :
    @IsIso _ _ _ _ (DCAG.CategoryTheory.BaseChange.map (derivedAdjunction f)
      (derivedAdjunction f')
      (derivedPullbackCompIso f' g ≪≫ derivedPullbackIsoOfPullbackModulesIso e₁)
      ((derivedPullbackCompIso g' f ≪≫ derivedPullbackIsoOfPullbackModulesIso e₂) ≪≫
        eqToIso (congrArg (fun φ : RingedToposHom X' Y ↦ derivedPullback φ) hh)) K) := by
  subst hh
  let := HasDerivedCategory.standard
    (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X'.O))
  let := HasDerivedCategory.standard
    (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
  let := HasDerivedCategory.standard
    (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y'.O))
  let := HasDerivedCategory.standard
    (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
  obtain ⟨I, hI, ⟨e⟩⟩ := DCAG.Cohomology.UnboundedComplexes.exists_isKInjective_iso
    DerivedCategory.Qh K
  refine DCAG.CategoryTheory.BaseChange.isIso_map_of_iso _ _ _ _ e.symm ?_
  refine isIso_derivedBaseChange_of_isKInjective e₁ e₂ _ _ (fun K ↦ ?_) hb I hI (hK I hI)
  simp [DCAG.Homology.mapHomotopyCategoryIso]

end AlgebraicGeometry.RingedToposHom

namespace AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Canonical

open DCAG.Cohomology.DerivedPullbackOfToposHom
open DCAG.Cohomology.DerivedPullbackCompositionOfToposHom
open DCAG.Cohomology.DerivedPushforward (derivedPushforward pushforwardOnHomotopy
  pushforwardMapHomotopy pullbackMapHomotopy pullbackAdjPushforwardMapHomotopy moduleQuasiIso)

/-- The pullbacks of modules along equal morphisms of algebraic spaces are isomorphic. -/
def smallEtalePullbackModulesCongr {X Y : AlgebraicSpaces B S hS} {a b : X ⟶ Y} (h : a = b) :
    (smallEtaleRingedToposHom B S hS a).toModulesHom.pullbackModules ≅
      (smallEtaleRingedToposHom B S hS b).toModulesHom.pullbackModules :=
  eqToIso (congrArg (fun c : X ⟶ Y ↦
    (smallEtaleRingedToposHom B S hS c).toModulesHom.pullbackModules) h)

variable {X Y X' Y' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y')
  (g' : X' ⟶ X)

/-- The isomorphism of the two pullbacks of modules of a commutative square of algebraic spaces. -/
def smallEtalePullbackModulesSquare (w : g' ≫ f = f' ≫ g) :
    (smallEtaleRingedToposHom B S hS g).toModulesHom.pullbackModules ⋙
        (smallEtaleRingedToposHom B S hS f').toModulesHom.pullbackModules ⟶
      (smallEtaleRingedToposHom B S hS f).toModulesHom.pullbackModules ⋙
        (smallEtaleRingedToposHom B S hS g').toModulesHom.pullbackModules :=
  ((RingedToposHom.pullbackModulesCompIso (smallEtaleRingedToposHom B S hS f')
      (smallEtaleRingedToposHom B S hS g)).symm ≪≫ pullbackModulesCompTransport B S hS f' g).hom ≫
    (smallEtalePullbackModulesCongr w.symm).hom ≫
    ((RingedToposHom.pullbackModulesCompIso (smallEtaleRingedToposHom B S hS g')
      (smallEtaleRingedToposHom B S hS f)).symm ≪≫ pullbackModulesCompTransport B S hS g' f).inv

/-- The isomorphism `smallEtalePullbackModulesSquare` is that of the base change theorem for
modules. -/
theorem smallEtalePullbackModulesSquare_eq (w : g' ≫ f = f' ≫ g) :
    smallEtalePullbackModulesSquare f g f' g' w =
      (smallEtaleToposPullbackCompIso f' g).hom ≫
        eqToHom (congrArg (fun m : X' ⟶ Y ↦
          (smallEtaleRingedToposHom B S hS m).toModulesHom.pullbackModules) w.symm) ≫
        (smallEtaleToposPullbackCompIso g' f).inv := by
  simp only [smallEtalePullbackModulesSquare, smallEtaleToposPullbackCompIso,
    smallEtalePullbackModulesCongr, pullbackModulesCompTransport_eq_compTwoIso,
    eqToIso.hom]

/-- Let `g` be étale. The base change map of modules `g^* f_* ⟶ f'_* (g')^*` is an isomorphism. -/
theorem isIso_mateEquiv_smallEtalePullbackModulesSquare {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'}
    {g' : X' ⟶ X} (sq : IsPullback g' f' f g) (hg : IsEtale B S hS g.hom) :
    IsIso (mateEquiv
      (RingedToposHom.pullbackAdjPushforwardModules (smallEtaleRingedToposHom B S hS f))
      (RingedToposHom.pullbackAdjPushforwardModules (smallEtaleRingedToposHom B S hS f'))
      (TwoSquare.mk _ _ _ _ (smallEtalePullbackModulesSquare f g f' g' sq.w))) := by
  simp only [smallEtalePullbackModulesSquare_eq]
  exact isIso_mateEquiv_smallEtaleToposPullbackCompIso_square g' f f' g sq hg

/-- The pullback along an étale morphism preserves K-injective complexes. -/
theorem isKInjective_pullbackModules_mapHomologicalComplex_of_isEtale
    {X Y : AlgebraicSpaces B S hS} (a : X ⟶ Y) (ha : IsEtale B S hS a.hom)
    (I : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) ℤ)
    (hI : I.IsKInjective) :
    CochainComplex.IsKInjective
      (((smallEtaleRingedToposHom B S hS a).toModulesHom.pullbackModules.mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I) := by
  have := etaleModulePullback_additive.{u, u} B S hS a ha
  have hE := isKInjective_etaleModulePullback B S hS a ha
    (etaleModuleLowerShriekAdjunction B S hS a ha) I hI
  refine (CochainComplex.isKInjective_iff_of_iso ?_).1 hE
  exact HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ ((pullbackModulesIsoModulePullback B S hS a ≪≫
      modulePullbackIsoEtaleModulePullback B S hS a ha).app (I.X n)).symm)
    (fun i j _ ↦ ((pullbackModulesIsoModulePullback B S hS a ≪≫
      modulePullbackIsoEtaleModulePullback B S hS a ha).inv.naturality (I.d i j)).symm)

/-- Let `f : X ⟶ Y` be a morphism of algebraic spaces and `g : Y' ⟶ Y` an étale morphism, with base
changes `f'` and `g'`. The base change map `Lg^* Rf_* K ⟶ Rf'_* L(g')^* K` is an isomorphism for
every `K` in `D(𝒪_X)`. -/
theorem isIso_smallEtaleDerivedModuleBaseChangeMap (sq : IsPullback g' f' f g)
    (hg : IsEtale B S hS g.hom) :
    ∀ K, @IsIso _ _ _ _ (smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' sq.w K) := by
  intro K
  have hg' : IsEtale B S hS g'.hom := isEtale_of_isPullback B S hS f' g' g f sq.flip hg
  have := preservesFiniteLimits_pullbackModules_of_isEtale B S hS g hg
  have := preservesFiniteLimits_pullbackModules_of_isEtale B S hS g' hg'
  exact RingedToposHom.isIso_derivedBaseChange_of_isIso_compositionSquare
    (isKInjective_pullbackModules_mapHomologicalComplex_of_isEtale g' hg')
    (pullbackModulesCompTransport B S hS f' g) (pullbackModulesCompTransport B S hS g' f)
    (congrArg (smallEtaleRingedToposHom B S hS) sq.w)
    (isIso_mateEquiv_smallEtalePullbackModulesSquare sq hg) K

end Canonical

end AlgebraicGeometry.Space

end
