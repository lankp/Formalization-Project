/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/ResolutionPropertyRelativelyAmple.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PropertiesOfSchemes.AmpleEventualGeneration.Generation
public import SchemeTheory.PropertiesOfSchemes.AmpleGlobalGeneration.Twist
public import SchemeTheory.PropertiesOfSchemes.AmpleLocalGeneration.FromExtension
public import Preliminaries.SheavesOfModules.Cohomology.GlobalGeneration.Stalks
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Pullback
public import SchemeTheory.PropertiesOfSchemes.InvertibleRankOneScheme.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteTypePullbackScheme
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import SchemeTheory.PropertiesOfSchemes.TensorStalkGenerators
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafWorldBridge
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerMultiplication
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleCompare
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import Preliminaries.SheavesOfModules.Perfect.ResolutionProperty
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.VectorBundleKGroup
public import SchemeTheory.MorphismsOfSchemes.RelativeAmple.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.TensorPower
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteLocallyFreeBiprod
public import SchemeTheory.PropertiesOfSchemes.ColimitClose.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.HProjective
public import SchemeTheory.ConstructionsOfSchemes.SymAlgebraQcohPieces.Basic
public import SchemeTheory.EtaleMorphismsOfSchemes.RelativeProjSeparated.Basic
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.Bridge
public import Preliminaries.DifferentialGradedSheaves.SheafSymmetricAlgebra.Transport
public import Preliminaries.SheavesOfModules.AffineSymmetricAlgebra.BaseChange
public import Preliminaries.SheavesOfModules.AffineSymmetricAlgebra.GradedPieces
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Assembled
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.Scheme
public import SchemeTheory.PropertiesOfSchemes.AmplePullback.TensorLargePowersReduction
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.SliceRestriction
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.PresentationDescent
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.BasicOpenLocalization
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.Pushforward

/-!
# The resolution property along a morphism carrying a relatively ample module

[Stacks, Tag 0FDD]: if `f : X ⟶ Y` is a morphism of schemes, `Y` is quasi-compact,
quasi-separated and has the resolution property, and some invertible `𝒪_X`-module is ample
relative to `f`, then `X` has the resolution property.

## Implementation notes

Let `F` be a finite type quasi-coherent `𝒪_X`-module and let `V₁, …, V_m` be a finite affine
open cover of the quasi-compact scheme `Y`, with `U_j = f⁻¹(V_j)`. Relative ampleness makes the
restriction of `L` to each `U_j` ample, so clause (7) of [Stacks, Tag 01Q3]
(`DCAG.AmpleLocalGeneration.quasiSeparatedSpace_and_isEventuallyGloballyGenerated_of_isAmple`)
applies on `U_j` and produces, for all sufficiently positive twists, finitely many global
sections of `F|_{U_j} ⊗ (L|_{U_j})^{⊗ n}` generating that module. Because that clause bounds the
degree from below rather than naming one degree, a single `n` works for every `j` — the maximum
over the finitely many `j` — so the whole argument runs with the one `𝒪_Y`-module
`f_*(F ⊗ L^{⊗ n})`. Those sections are sections of `f_*(F ⊗ L^{⊗ n})` over `V_j`;
[Stacks, Tag 01PG], in the form
`DCAG.Tag07RMSectionLift.exists_hom_forall_mem_range_pushforward`, puts all of them inside one
finite type quasi-coherent submodule `E`, the resolution property of `Y` covers `E` by a finite
locally free `E'`, and the transpose along `pullback f ⊣ pushforward f` of the composite
`E' ⟶ E ⟶ f_*(F ⊗ L^{⊗ n})` is an epimorphism `f^*E' ⟶ F ⊗ L^{⊗ n}`. Tensoring with
`L^{⊗ (-n)}`, which is an equivalence of categories, untwists it to an epimorphism from the
finite locally free module `f^*E' ⊗ L^{⊗ (-n)}` onto `F`.

Two comparisons carry the weight of the proof.

* `restrictTwistIso` identifies the restriction of the global twist `F ⊗ L^{⊗ n}` to an open
  with the twist formed on that open, which is what lets the sections produced on `U_j` be read
  as sections of the global module over `U_j`. It is assembled from
  `Scheme.Modules.restrictFunctorIsoPullback`, [Stacks, Tag 01CD] for a morphism of schemes
  (`DCAG.RelativeVeryAmple.pullbackTensorModulesIso`) and
  `DCAG.RelativeVeryAmple.pullbackTensorPowModuleIso`. The last of these is stated for a
  natural number exponent, which costs nothing here: the clause (7) threshold may be raised to a
  nonnegative degree before it is used.
* `epi_of_forall_open_generators` reduces being an epimorphism to the existence, near each
  point, of generating sections of the restriction of the target whose germs lie in the range of
  the stalk map. Only surjectivity — not any statement about spans — crosses the comparison of
  the stalk of a restriction with the stalk of the original module
  (`Scheme.Modules.restrictStalkNatIso`), so no semilinearity over the stalk map of the open
  immersion is needed: the spanning hypothesis is used on the open subscheme, where the two
  stalks carry the same ring.

The germ of a lifted section is placed in the range of the transposed morphism by
`mem_range_stalk_pushforward`, which uses only that an epimorphism is surjective on stalks, that
a stalk element is the germ of a section over some open, and the triangle identity
`φ = unit ≫ f_*(φ')` evaluated on sections. The counit of the adjunction is never evaluated on
a stalk.

Quasi-compactness of `f` is part of relative ampleness, and quasi-separatedness of `f` is not an
extra assumption either: the quasi-separatedness of each `U_j` is the first conjunct of the
clause (7) theorem above, and `quasiSeparatedSpace_of_forall_preimage` assembles those into
quasi-separatedness of `X` itself, whence `QuasiSeparated f`. That assembly is a direct argument
rather than an appeal to locality on the target: for affine opens `A`, `B` of `X` it covers
`A ∩ B` by the finitely many `A ∩ B ∩ U_j` and applies quasi-separatedness of `U_j` to the pair
`A ∩ U_j`, `B ∩ U_j`, whose compactness is `isCompact_inter_preimage` — the morphism
`A ⟶ Y` out of the affine `A` is quasi-compact because `Y` is quasi-separated, so it pulls the
compact open `V_j` back to a compact set. The argument is direct rather than an appeal to
Mathlib's locality of quasi-separatedness on the target, whose carrying instance is not
reachable by instance synthesis at the transparency this context provides.

## References

* [Stacks Project, Tag 0FDD](https://stacks.math.columbia.edu/tag/0FDD)
* [Stacks Project, Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3)
* [Stacks Project, Tag 01PG](https://stacks.math.columbia.edu/tag/01PG)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TopologicalSpace RingedSpaceModuleAdjunction
open DCAG.Ample (IsInvertibleModule tensorPowModule)
open scoped DCAG.ModuleStalk

universe u

namespace AlgebraicGeometry

attribute [local instance] DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

variable {X Y : Scheme.{u}}

/-- The stalk map of a morphism of `𝒪_X`-modules carries the germ of a section to the germ of its
image. -/
private theorem stalk_map_germ {M N : X.Modules} (φ : M ⟶ N) (x : X)
    (W : X.Opens) (hx : x ∈ W) (t : Γ(M, W)) :
    ((SheafOfModules.stalkFunctor X.ringCatSheaf x).map φ).hom
        ((TopCat.Presheaf.germ M.presheaf W x hx).hom t) =
      (TopCat.Presheaf.germ N.presheaf W x hx).hom (φ.app W t) := by
  change (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
      ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map φ.val) _ = _
  exact TopCat.Presheaf.stalkFunctor_map_germ_apply W x hx
    ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map φ.val) t

section RestrictStalk

variable {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {M N : X.Modules} (x : U)

/-- The comparison of the stalk at `x` of the restriction of `M` along an open immersion `j` with
the stalk of `M` at `j x`, as a map of underlying types. -/
private def restrictStalkHom (M : X.Modules) :
    ((SheafOfModules.stalkFunctor U.ringCatSheaf x).obj
        ((Scheme.Modules.restrictFunctor j).obj M) : Type u) →
      ((SheafOfModules.stalkFunctor X.ringCatSheaf (j.base x)).obj M : Type u) :=
  fun z => ((Scheme.Modules.restrictStalkNatIso j x).hom.app M).hom z

/-- The stalk comparison for a restriction along an open immersion is bijective. -/
private theorem bijective_restrictStalkHom (M : X.Modules) :
    Function.Bijective (restrictStalkHom j x M) :=
  ConcreteCategory.bijective_of_isIso ((Scheme.Modules.restrictStalkNatIso j x).hom.app M)

/-- The stalk comparison for a restriction along an open immersion is natural in the module. -/
private theorem restrictStalkHom_naturality (φ : M ⟶ N) (z) :
    restrictStalkHom j x N
        (((SheafOfModules.stalkFunctor U.ringCatSheaf x).map
          ((Scheme.Modules.restrictFunctor j).map φ)).hom z) =
      ((SheafOfModules.stalkFunctor X.ringCatSheaf (j.base x)).map φ).hom
        (restrictStalkHom j x M z) :=
  ConcreteCategory.congr_hom ((Scheme.Modules.restrictStalkNatIso j x).hom.naturality φ) z

/-- The stalk comparison for a restriction along an open immersion carries the germ of a section
over an open to the germ of that section over its image. -/
private theorem restrictStalkHom_germ (M : X.Modules) (W : U.Opens) (hw : x ∈ W)
    (s : Γ((Scheme.Modules.restrictFunctor j).obj M, W)) :
    restrictStalkHom j x M
        ((TopCat.Presheaf.germ ((Scheme.Modules.restrictFunctor j).obj M).val.presheaf W x
          hw).hom s) =
      (TopCat.Presheaf.germ M.presheaf (j ''ᵁ W) (j.base x) (by simpa using hw)).hom s :=
  ConcreteCategory.congr_hom
    (Scheme.Modules.germ_restrictStalkNatIso_hom_app j x M (U := W) hw) s

/-- A morphism of `𝒪_X`-modules surjective on the stalk at `x` of its restriction along an open
immersion is surjective on the stalk at the image of `x`. -/
private theorem surjective_stalk_of_restrict (φ : M ⟶ N)
    (h : Function.Surjective ((SheafOfModules.stalkFunctor U.ringCatSheaf x).map
            ((Scheme.Modules.restrictFunctor j).map φ)).hom) :
    Function.Surjective ((SheafOfModules.stalkFunctor X.ringCatSheaf (j.base x)).map φ).hom := by
  intro y
  obtain ⟨ζ, hζ⟩ := (bijective_restrictStalkHom j x N).2 y
  obtain ⟨ξ, hξ⟩ := h ζ
  exact ⟨restrictStalkHom j x M ξ, by
    rw [← restrictStalkHom_naturality j x φ ξ, hξ, hζ]⟩

/-- A stalk element whose comparison image lies in the range of the stalk map of `φ` lies in the
range of the stalk map of the restriction of `φ` along an open immersion. -/
private theorem mem_range_restrict_of_mem_range (φ : M ⟶ N) (w) (h : restrictStalkHom j x N w ∈
      Set.range ((SheafOfModules.stalkFunctor X.ringCatSheaf (j.base x)).map φ).hom) :
    w ∈ Set.range ((SheafOfModules.stalkFunctor U.ringCatSheaf x).map
      ((Scheme.Modules.restrictFunctor j).map φ)).hom := by
  obtain ⟨η, hη⟩ := h
  obtain ⟨ξ, hξ⟩ := (bijective_restrictStalkHom j x M).2 η
  refine ⟨ξ, (bijective_restrictStalkHom j x N).1 ?_⟩
  rw [restrictStalkHom_naturality j x φ ξ, hξ, hη]

/-- A section of `N` over the image of an open whose germ lies in the range of the stalk map of
`φ` has, read as a section of the restriction of `N`, its germ in the range of the stalk map of
the restriction of `φ`. -/
private theorem mem_range_restrict_germ (φ : M ⟶ N) (W : U.Opens) (hw : x ∈ W)
    (s : Γ((Scheme.Modules.restrictFunctor j).obj N, W))
    (h : (TopCat.Presheaf.germ N.presheaf (j ''ᵁ W) (j.base x) (by simpa using hw)).hom s ∈
      Set.range ((SheafOfModules.stalkFunctor X.ringCatSheaf (j.base x)).map φ).hom) :
    (TopCat.Presheaf.germ ((Scheme.Modules.restrictFunctor j).obj N).val.presheaf W x hw).hom s ∈
      Set.range ((SheafOfModules.stalkFunctor U.ringCatSheaf x).map
        ((Scheme.Modules.restrictFunctor j).map φ)).hom :=
  mem_range_restrict_of_mem_range j x φ _ (by rw [restrictStalkHom_germ]; exact h)

end RestrictStalk

/-- The stalk map of a composite of morphisms of `𝒪_X`-modules is the composite of the stalk
maps. -/
private theorem stalk_map_comp {M N P : X.Modules} (a : M ⟶ N) (b : N ⟶ P) (x : X) (z) :
    ((SheafOfModules.stalkFunctor X.ringCatSheaf x).map (a ≫ b)).hom z =
      ((SheafOfModules.stalkFunctor X.ringCatSheaf x).map b).hom
        (((SheafOfModules.stalkFunctor X.ringCatSheaf x).map a).hom z) :=
  ConcreteCategory.congr_hom ((SheafOfModules.stalkFunctor X.ringCatSheaf x).map_comp a b) z

/-- A morphism of `𝒪_X`-modules commutes with restriction of sections to a smaller open. -/
private theorem app_naturality {M N : X.Modules} (φ : M ⟶ N) {U V : X.Opens} (i : U ⟶ V)
    (t : Γ(M, V)) : N.presheaf.map i.op (φ.app V t) = φ.app U (M.presheaf.map i.op t) :=
  (ConcreteCategory.congr_hom (φ.mapPresheaf.naturality i.op) t).symm

/-- For an epimorphism `q` of `𝒪_Y`-modules and `e : E ⟶ f_*G`, the germ at a point of `X` of a
section of `G` in the image of `e` lies in the range of the stalk map of the transpose of `q ≫ e`
along `pullback f ⊣ pushforward f`. -/
private theorem mem_range_stalk_pushforward (f : X ⟶ Y) {E' E : Y.Modules} {G : X.Modules}
    (q : E' ⟶ E) [Epi q] (e : E ⟶ (Scheme.Modules.pushforward f).obj G)
    (V : Y.Opens) (a : Γ(E, V)) (x : X) (hx : f.base x ∈ V) :
    (TopCat.Presheaf.germ G.presheaf (f ⁻¹ᵁ V) x hx).hom (e.app V a) ∈
      Set.range ((SheafOfModules.stalkFunctor X.ringCatSheaf x).map
        (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv E' G).symm (q ≫ e))).hom := by
  have hunit : q ≫ e = (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E' ≫
      (Scheme.Modules.pushforward f).map
        (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv E' G).symm (q ≫ e)) := by
    exact (Equiv.apply_symm_apply _ _).symm.trans (Adjunction.homEquiv_unit _ _ _ _)
  obtain ⟨b, hb⟩ := (epi_iff_stalk_surjective Y.ringCatSheaf q).mp ‹Epi q› (f.base x)
      ((TopCat.Presheaf.germ E.presheaf V (f.base x) hx).hom a)
  obtain ⟨W, hyW, a', ha'⟩ := TopCat.Presheaf.exists_germ_eq E'.presheaf b
  have h1 : (TopCat.Presheaf.germ ((Scheme.Modules.pushforward f).obj G).presheaf W
          (f.base x) hyW).hom ((q ≫ e).app W a') =
      (TopCat.Presheaf.germ ((Scheme.Modules.pushforward f).obj G).presheaf V
          (f.base x) hx).hom (e.app V a) :=
    (stalk_map_germ (q ≫ e) (f.base x) W hyW a').symm.trans
      ((stalk_map_comp q e (f.base x)
          ((TopCat.Presheaf.germ E'.presheaf W (f.base x) hyW).hom a')).trans
        ((congrArg (fun w =>
              ((SheafOfModules.stalkFunctor Y.ringCatSheaf (f.base x)).map e).hom w)
            ((congrArg (fun w =>
              ((SheafOfModules.stalkFunctor Y.ringCatSheaf (f.base x)).map q).hom w)
              ha').trans hb)).trans (stalk_map_germ e (f.base x) V hx a)))
  obtain ⟨W', hyW', iW, iV, heq⟩ := TopCat.Presheaf.germ_eq
    ((Scheme.Modules.pushforward f).obj G).presheaf (f.base x) hyW hx
    ((q ≫ e).app W a') (e.app V a) h1
  rw [app_naturality (q ≫ e) iW a'] at heq
  refine ⟨(TopCat.Presheaf.germ ((Scheme.Modules.pullback f).obj E').presheaf (f ⁻¹ᵁ W') x
    hyW').hom (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E').app W'
      (E'.presheaf.map iW.op a')), ?_⟩
  rw [stalk_map_germ _ x (f ⁻¹ᵁ W') hyW'
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E').app W'
      (E'.presheaf.map iW.op a'))]
  have h2 : (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv E' G).symm
        (q ≫ e)).app (f ⁻¹ᵁ W')
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E').app W'
          (E'.presheaf.map iW.op a')) =
      (q ≫ e).app W' (E'.presheaf.map iW.op a') :=
    (congrArg (fun ψ => Scheme.Modules.Hom.app ψ W' (E'.presheaf.map iW.op a')) hunit).symm
  rw [h2, heq]
  exact TopCat.Presheaf.germ_res_apply G.presheaf
    ((TopologicalSpace.Opens.map f.base).map iV) x hyW' (e.app V a)

/-- A morphism of `𝒪_X`-modules surjective on every stalk is an epimorphism. -/
private theorem epi_of_stalk_surjective {M N : X.Modules} (φ : M ⟶ N)
    (h : ∀ x : X, Function.Surjective
      ((SheafOfModules.stalkFunctor X.ringCatSheaf x).map φ).hom) : Epi φ :=
  (epi_iff_stalk_surjective X.ringCatSheaf φ).mpr h

end AlgebraicGeometry

end
