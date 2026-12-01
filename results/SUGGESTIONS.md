# Suggestions for the manuscripts

What the formalization suggests changing in GL26 and LP26: one entry per result where the Lean
statement or proof differs from the manuscript, by number and TeX label, in the order of the
papers.  A result that is not listed was formalized as stated, by the paper's argument.  This
file replaces the earlier ledger of deviations (removed on 1 December 2026); it is written by
hand, not generated, and is the maintainer's working list for the revision.  The same
differences are recorded in the Lean docstrings (`Deviation (statement):`, `Deviation (proof):`,
`Deviation (stronger):`).

The LaTeX blocks are in the manuscripts' macros, labels and citation keys and follow the
maintainer's conventions (`manuscripts/LATEX_CONVENTIONS.md`), to be pasted in place
of the current statement or proof (51 statements, 23 proofs).  They were written from the Lean
statements and proofs and checked for syntax only: nobody has yet read them mathematically
against the Lean code, so read each one before adopting it.  Where an entry says "No LaTeX
prepared", none was written.

Each entry is marked **Please check**, **Hypotheses can be weakened**, **Alternative proof**
(or both), or **Nothing to change**.

## Overview

### Please check (6)

1. **Proposition 12.8** (`prop:relatively_perfect_locus`): a possible gap in the proof.  For
   $|S|\setminus S_1\subseteq |f_1|(|Y_1|\setminus U)$ the paper applies Proposition 3.12 on the
   fibre $Y_1^p$ to $\mathbf{L}(t_1^p)^\ast M$, which is pseudocoherent but need not be bounded
   ($t_1^p$ is not flat), while Proposition 3.12 is for $D^b_{\operatorname{coh}}$.  A replacement
   proof (by contrapositive, on $Y_1$) and a statement with explicit hypotheses are given.
2. **Proposition 5.6** (`prop:preservation_of_perfect`): a hypothesis to add.  The paper assumes
   only $S$ quasi-compact quasi-separated; Definition 5.1 and the proof need $Y_1$, $Y_2$
   quasi-compact quasi-separated.
3. **Proposition 9.3** (`prop:right_adjoint_pullback`): a sentence to settle.  "The kernel of the
   right adjoint is a bounded pseudocoherent complex": literally that kernel is
   $\mathbf{L}(t^\prime)^\ast K^\prime$, while the proof treats $K^\prime$; they agree for $t=1$.  Both are true and
   formalized.
4. **Lemma 5.15** (`lem:upper_shriek_coherent_cohomology`): a source comment.  "Use that t and t_i
   are of finite tor-dimension" is not needed; case (2) of Lemma 2.23 applies.
5. **Lemma 2.23** (`lem:neeman188`): wording.  "Perfect" (formalized) versus "of finite Tor
   dimension" (paper) in the second part, case (1); they agree by Stacks 068B, not formalized.
6. **Lemma 2.11** (`lem:internal_hom`): wording.  "Locally bounded below" versus
   $L\in D^+_{\operatorname{qc}}(X)$.

### Hypotheses that can be weakened (55; 17 also have a new proof)

| Result | What can go |
|---|---|
| Lem 2.4 | "$\mathcal{T}$ compactly generated" |
| Rmk 2.6 | coproduct-preservation in (1) ⇒ (2), (3) ⇒ (4) |
| Lem 2.8 | "decent" |
| Lem 2.15, 3.8, Prop 4.6 | "quasi-compact quasi-separated" on the spaces |
| Lem 2.16 | quasi-compact quasi-separated; only existence of the coherators is used |
| Lem 2.24 | holds for $f$ as in Stacks 0E55 |
| Lem 2.25 | Noetherian, flat; only $f$ proper |
| Lem 2.26 | only $f_1$ proper flat, $f_2$ proper; $f_3$ arbitrary |
| Lem 3.1, 3.2, 3.3 | quasi-compactness of $X$ |
| Lem 3.4 | quasi-separatedness |
| Lem 3.5 | quasi-compact quasi-separated, for "$\mathbf{L}s^\ast E$ perfect ⇒ $E$ perfect" |
| Lem 3.7 | Noetherian, $E\in D_{\operatorname{qc}}$ |
| Lem 3.9 | closedness of $p$ |
| Prop 3.12, Cor 4.7, Thm 4.8 | quasi-separatedness; quasi-compact suffices |
| Lem 4.3 | $f$ quasi-compact quasi-separated and $X$ quasi-compact suffice |
| Lem 5.3 | $\mathcal{O}_X$ can be any $P\in D^b_{\operatorname{qc}}(X)$ |
| Prop 5.12 | the canonical map is an isomorphism, naturally in $B$ |
| Prop 5.16 | proper, Noetherian, pseudo-coherent |
| Thm 5.18, Prop 6.2 "⇐" | proper, Noetherian |
| Lem 6.10 | only $f_1$, $f_2$ flat |
| Lem 6.11, 10.1 | only the flat / quasi-compact quasi-separated properties the proof uses |
| Lem 6.12 | "flat" |
| Lem 6.13 | all of Setup 2.20 and $K\in D^b_{\operatorname{coh}}$ |
| Prop 6.15, Thm 6.16 | over $Y_1$: only $f_1$ proper, $f_2$ proper flat |
| Cor 6.18 | any hypothesis on $K$; flatness of $f_1$ |
| Lem 7.12, 7.17 | quasi-compact quasi-separated and $D_{\operatorname{qc}}$: any commutative square, on $D(\mathcal{O})$ |
| Lem 8.5 | "flat" |
| Lem 9.1 | $Y$, $Y^\prime$ Noetherian (quasi-compact quasi-separated suffices) |
| Lem 9.5 | holds under "$K$ is $p_1$-quasi-perfect" |
| Prop 10.5 | holds for any $K$, $K^\prime$ and any pair of adjunctions |
| Lem 11.1, Prop 11.4 | Noetherian; in 11.4 also "$t$ affine" |
| Lem 12.7 | $S$ Noetherian, $f_i$ proper; any representative |
| Thm 12.9 | "$T$ Noetherian" in (2) |
| Lem A.1 | existence of the $t$-structure and two side hypotheses |
| Lem A.2, A.3 | most hypotheses on $f$, $X$, $j$ |
| Lem A.6 | holds for every closed $W\subseteq Z$ |
| Lem B.2, B.4, B.5 | $T$ need not be an autoequivalence |
| Lem B.7 | $F$, $G$ need not be triangulated |
| Lem B.10 | uniqueness needs only $\eta$ trinatural |
| LP26 Lem 5.6 | the generation hypothesis on $G^\prime$ |
| LP26 Lem 5.7 | quasi-separatedness, quasi-compactness of $U$, $V$ |

### Alternative proofs (28)

With unchanged statements (11):

* **Thm 1.7**: no algebraic closure; the Seidel–Thomas twist in place of the cited Prop. 2.16.
* **Rmk 2.7**: without Remark 2.6.
* **Lem 5.4**: without Lemma 2.19.
* **Lem 6.7**: derived fibres and Stacks 0BYP in place of stalks.
* **Lem 6.14**: without Corollary 1.4 or a classical generator.
* **Lem 9.2**: without Lemma 9.1.
* **Lem 10.9**: with the right adjoint; without Lemma 9.5, Theorem 5.18, Lemma 5.15.
* **Prop 10.11**: unit and counit on $D_{\operatorname{qc}}$, then Lemma 10.9.
* **Prop 10.12**: without Proposition 9.3 and Lemma 9.2.
* **Thm 12.3**: without Lemma 12.2.
* **Cor 12.4**: from Lemma 12.2 directly.

Together with weakened hypotheses (17): Lem 2.4, Rmk 2.6, Lem 2.8, 2.15, 3.4, 3.7, Thm 4.8,
Prop 6.2, Lem 6.10, 6.12, 6.13, Prop 6.15, Thm 6.16, Cor 6.18, Lem 7.17, 8.5, B.4.

### Nothing to change (4)

Lemma 2.13 (the shift clause is not formalized), Lemma 2.21 (case (1) is not formalized and not
used), Lemma A.9 and Definition B.8 (rendered slightly differently in Lean).

### If Section 7 is revised

Lemmas 7.12 and 7.17 hold for arbitrary commutative squares on $D(\mathcal{O})$, and 7.17 (1) has
a proof by vertical pasting of mates (below).

## GL26

### Thm 1.7 (`thm:elliptic_fibration_autoequivalence`) — Alternative proof

The proof can avoid the algebraic closure and the citation of Hernández Ruipérez–López Martín–Sancho de Salas, Prop. 2.16.
* The representative $\operatorname{Spec}(k)\to X$ of Reminder 11.2 can be used as it is: a geometrically integral proper curve $C$ over $k$ already has $H^0(C,\mathcal{O}_C)=k$, and the needed facts hold over $k$: $H^n(C,\mathcal{O}_C)=0$ for $n\neq 0,1$; $H^1(C,\mathcal{O}_C)$ is one-dimensional; $\omega_C\cong\mathcal{O}_C$ (invertible, degree $0$, a nonzero section); hence $\pi^\times\mathcal{O}_{\operatorname{Spec}(k)}\cong\mathcal{O}_C[1]$ and Serre vanishing.
* So $\mathcal{O}_C$ is a spherical object of $D^b_{\operatorname{coh}}(C)$, and on the fibre $\Phi_{C_f}$ is the twist along $\mathcal{O}_C$, an equivalence by Seidel–Thomas. Theorem 10.13 is applied to $C_f=\mathcal{I}_{\Delta_f}[1]$ and the shift is undone at the end.
No LaTeX was prepared for this one; say if you want a written-out proof.

### Lem 2.4 (`lem:localizing_iff_cpt_gen`) — Hypotheses can be weakened; alternative proof

* The hypothesis that $\mathcal{T}$ is compactly generated can be dropped: only small coproducts in $\mathcal{T}$ and compactness of $G$ are used.
* The direction "$G$ compactly generates $\Rightarrow \overline{\langle G\rangle}=\mathcal{T}$" can be proved from Stacks 09SN (every object is a homotopy colimit of cells built from sums of shifts of $G$) in place of the Bousfield localization triangle from Neeman's book.

Replacement statement:

```latex
\begin{lemma}
	\label{lem:localizing_iff_cpt_gen}
	Assume $\mathcal{T}$ has small coproducts.
	Then $G\in \mathcal{T}^c$ compactly generates $\mathcal{T}$ if, and only if, $\overline{\langle G \rangle} = \mathcal{T}$.
\end{lemma}
```

Replacement proof:

```latex
\begin{proof}
	Suppose $G$ compactly generates $\mathcal{T}$.
	Let $\mathcal{L}\subseteq \mathcal{T}$ be a localizing subcategory containing $G$, and let $E\in \mathcal{T}$.
	By \cite[\href{https://stacks.math.columbia.edu/tag/09SN}{Tag 09SN}]{StacksProject}, $E$ is a homotopy colimit of a sequence $E_0 \to E_1 \to E_2 \to \cdots$, where $E_0$ is a coproduct of shifts of $G$ and each $E_n \to E_{n+1}$ fits in a distinguished triangle
	\begin{displaymath}
		Y_n \to E_n \to E_{n+1} \to Y_n[1]
	\end{displaymath}
	with $Y_n$ a coproduct of shifts of $G$.
	Every coproduct of shifts of $G$ belongs to $\mathcal{L}$, so $E_n\in \mathcal{L}$ for all $n$ by induction on $n$.
	The homotopy colimit $E$ is the cone of a morphism $\coprod_{n} E_n \to \coprod_{n} E_n$, and hence $E\in \mathcal{L}$.
	Thus, $\overline{\langle G \rangle} = \mathcal{T}$.

	Conversely, suppose $\overline{\langle G \rangle} = \mathcal{T}$, and let $E\in \mathcal{T}$ satisfy $\operatorname{Hom}(G[n],E)=0$ for all $n\in \mathbb{Z}$.
	The objects $A\in \mathcal{T}$ such that $\operatorname{Hom}(A[n],E)=0$ for all $n\in \mathbb{Z}$ form a localizing subcategory of $\mathcal{T}$ containing $G$.
	Hence, it is $\mathcal{T}$; in particular, $\operatorname{Hom}(E,E)=0$, and so $E\cong 0$.
	Therefore, $G$ compactly generates $\mathcal{T}$.
\end{proof}
```

### Rmk 2.6 (`rmk:equivalences_induced`) — Hypotheses can be weakened; alternative proof

* (1) $\Rightarrow$ (2) and (3) $\Rightarrow$ (4) hold for every exact $\Phi$, not necessarily coproduct-preserving.
* (1) $\Rightarrow$ (2) $\Rightarrow$ (3) $\Rightarrow$ (4) can be proved without Canonaco–Haesemeyer–Neeman–Stellari, Theorem B, from intrinsic descriptions of $D^-_{\operatorname{coh}}$, $D^b_{\operatorname{coh}}$ and $\operatorname{Perf}$ that any equivalence preserves (LP26 Lemma 5.9 with Lemma A.9; Lemma 6.1; Stacks 09MB with Proposition 3.12). (4) $\Rightarrow$ (1) is the paper's argument.

Replacement statement:

```latex
\begin{remark}
	\label{rmk:equivalences_induced}
	For $i=1,2$, let $Y_i$ be Noetherian algebraic spaces.
	By \cite[Corollary 1.2]{Lank:2026d}, each $D_{\operatorname{qc}}(Y_i)$ is a weakly approximable triangulated category which is coherent.
	See \cite[Definition 1.25]{Neeman:2026} and \cite[Definition 10.1.1]{Canonaco/Haesemeyer/Neeman/Stellari:2024} for details.
	Let $\Phi\colon D_{\operatorname{qc}}(Y_1) \to D_{\operatorname{qc}}(Y_2)$ be an exact functor that preserves coproducts.
	The following are equivalent:
	\begin{enumerate}
		\item \label{rmk:equivalences_induced1} $\Phi$ is an equivalence
		\item \label{rmk:equivalences_induced2} $\Phi$ restricts to an equivalence on $D^-_{\operatorname{coh}}$
		\item \label{rmk:equivalences_induced3} $\Phi$ restricts to an equivalence on $D^b_{\operatorname{coh}}$
		\item \label{rmk:equivalences_induced4} $\Phi$ restricts to an equivalence on $\operatorname{Perf}$.
	\end{enumerate}
	The implications $\eqref{rmk:equivalences_induced1} \implies \eqref{rmk:equivalences_induced2} \implies \eqref{rmk:equivalences_induced3} \implies \eqref{rmk:equivalences_induced4}$ follow from \cite[Theorem B]{Canonaco/Haesemeyer/Neeman/Stellari:2024}.
	In our setting they can be seen directly, because each subcategory admits a description that is preserved by equivalences.
	Let $X$ be a Noetherian algebraic space and $G$ a compact generator of $D_{\operatorname{qc}}(X)$.

	$\eqref{rmk:equivalences_induced1} \implies \eqref{rmk:equivalences_induced2}$:
	By \cite[Lemma 5.9]{Lank:2026d}, an object $E\in D_{\operatorname{qc}}(X)$ belongs to $D^-_{\operatorname{coh}}(X)$ if, and only if, for every $n\geq 0$ there is a distinguished triangle $D \to E \to F \to D[1]$ with $D$ compact and $F\in D^{\leq -n}_{\operatorname{qc}}(X)$.
	Since the standard $t$-structure is in the preferred equivalence class (\Cref{lem:preferred_eq_class}), the condition on $F$ may be replaced by $F[-n]\in \overline{\langle G \rangle}^{(-\infty,0]}$.
	Here $\overline{\langle G \rangle}^{(-\infty,0]}$ is the class of objects $A$ with $\operatorname{Hom}(A,B)=0$ for all $B$ satisfying $\operatorname{Hom}(G[j],B)=0$ for every $j\geq 0$.
	An equivalence sends compact generators to compact generators, so it preserves this description.

	$\eqref{rmk:equivalences_induced2} \implies \eqref{rmk:equivalences_induced3}$:
	An object $F\in D^-_{\operatorname{coh}}(X)$ belongs to $D^b_{\operatorname{coh}}(X)$ if, and only if, for every $A\in D^-_{\operatorname{coh}}(X)$ one has $\operatorname{Hom}(A[t],F)=0$ for $t\gg 0$.
	Indeed, if $F$ is bounded below, this holds because $A$ is bounded above.
	Conversely, taking $A=G$, \Cref{lem:boundedness_via_coaisle} shows $F$ is bounded below.

	$\eqref{rmk:equivalences_induced3} \implies \eqref{rmk:equivalences_induced4}$:
	An object $E\in D^b_{\operatorname{coh}}(X)$ is perfect if, and only if, for every $F\in D^b_{\operatorname{coh}}(X)$ one has $\operatorname{Hom}(E,F[n])=0$ for $n\gg 0$.
	If $E$ is perfect, then $\operatorname{Hom}(E,F[n])=0$ for all but finitely many $n$ because $F$ is bounded \cite[\href{https://stacks.math.columbia.edu/tag/09MB}{Tag 09MB}]{StacksProject}.
	Conversely, let $p\in |X|$ be a closed point.
	As in the proof of \Cref{thm:stacky_all_coincide}, there is a representative $i\colon \operatorname{Spec}(k) \to X$ of $p$ which is a closed immersion, and so $\mathbf{R}i_\ast \mathcal{O}_{\operatorname{Spec}(k)}\in D^b_{\operatorname{coh}}(X)$.
	By adjunction, $\operatorname{Hom}(\mathbf{L}i^\ast E, \mathcal{O}_{\operatorname{Spec}(k)}[n]) \cong \operatorname{Hom}(E, \mathbf{R}i_\ast \mathcal{O}_{\operatorname{Spec}(k)}[n]) = 0$ for $n\gg 0$.
	Over the field $k$, the left hand side is the dual of $\mathcal{H}^{-n}(\mathbf{L}i^\ast E)$, so $\mathbf{L}i^\ast E$ is bounded below.
	It is bounded above because $E$ is.
	Hence, $\mathbf{L}i^\ast E\in D^b_{\operatorname{qc}}(\operatorname{Spec}(k))$, and $E$ is perfect by \Cref{prop:perfectness} (specifically, $\eqref{prop:perfectness4_some_closed} \implies \eqref{prop:perfectness1}$), which applies as $E$ is a bounded pseudocoherent complex.

	Additionally, if $\eqref{rmk:equivalences_induced4}$ holds, then $\Phi$ admits a right adjoint that preserves small coproducts \cite[Theorem 5.1]{Neeman:1996}.
	Hence, \Cref{lem:equivalence_or_fully_faithful_via_compacts} tells us $\eqref{rmk:equivalences_induced4} \implies \eqref{rmk:equivalences_induced1}$.
	In the particular case $\Phi=\Phi_K$ is a relative Fourier--Mukai transform with a relative perfect kernel $K$ over each $Y_i$, the fact that \eqref{rmk:equivalences_induced1}, \eqref{rmk:equivalences_induced3}, \eqref{rmk:equivalences_induced4} are equivalent can be proven without resorting to weak approximability, see \Cref{lem:equivalences_induced}.
\end{remark}
```

### Rmk 2.7 (`rem:rel_perfect_is_free`) — Alternative proof

For $D^b_{\operatorname{coh}}$, Remark 2.6 need not be quoted: $\Phi_K(A)$ is pseudo-coherent (Stacks 09J9, $\mathbf{R}(p_2)_\ast$ proper) and bounded below by Lemma 6.1 applied to a compact generator of $D_{\operatorname{qc}}(Y_2)$.

Replacement proof:

```latex
\begin{proof}
	If $\Phi_K$ induces an equivalence on $D_{\operatorname{coh}}^-$, $D_{\operatorname{coh}}^b$ or $\operatorname{Perf}$, then $\Phi_K\colon D_{\operatorname{qc}}(Y_1) \to D_{\operatorname{qc}}(Y_2)$ is an equivalence by \Cref{rmk:equivalences_induced}.
	So we may assume $\Phi_K\colon D_{\operatorname{qc}}(Y_1) \to D_{\operatorname{qc}}(Y_2)$ is an equivalence, with quasi-inverse $\Psi$.
	Denote by $p_i\colon Y_1 \times_{S} Y_2 \to Y_i$ the natural projections.
	By \Cref{cor:preservation}, it suffices to show $\Phi_K (\operatorname{Perf}(Y_1))\subseteq \operatorname{Perf}(Y_2)$ and $\Phi_K (D^b_{\operatorname{coh}}(Y_1))\subseteq D^b_{\operatorname{coh}}(Y_2)$.

	An equivalence preserves compact objects, which on $Y_i$ coincide with the perfect complexes \cite[\href{https://stacks.math.columbia.edu/tag/09M8}{Tag 09M8}]{StacksProject}.
	Hence, $\Phi_K (\operatorname{Perf}(Y_1))\subseteq \operatorname{Perf}(Y_2)$.

	Let $A\in D^b_{\operatorname{coh}}(Y_1)$ and set $B := \Phi_K(A) = \mathbf{R}(p_2)_\ast (\mathbf{L}p_1^\ast A \otimes^{\mathbf{L}} K)$.
	Since $A$ and $K$ are pseudocoherent and $p_2$ is proper, $B$ is pseudocoherent by \cite[\href{https://stacks.math.columbia.edu/tag/08H4}{Tags 08H4}, \href{https://stacks.math.columbia.edu/tag/09J9}{09J9}, and \href{https://stacks.math.columbia.edu/tag/0D0R}{0D0R}]{StacksProject}; in particular, $B\in D^-_{\operatorname{coh}}(Y_2)$.
	It remains to show $B$ is bounded below.
	Let $G_2$ be a compact generator for $D_{\operatorname{qc}}(Y_2)$.
	For all $t\in \mathbb{Z}$,
	\begin{displaymath}
		\operatorname{Hom}(G_2[t], B) \cong \operatorname{Hom}(\Psi(G_2)[t], A).
	\end{displaymath}
	As $\Psi$ is an equivalence, $\Psi(G_2)$ is compact, hence perfect \cite[\href{https://stacks.math.columbia.edu/tag/09M8}{Tag 09M8}]{StacksProject}, and so bounded above as $Y_1$ is quasi-compact.
	Since $A$ is bounded below, it follows that $\operatorname{Hom}(\Psi(G_2)[t], A)\cong 0$ for $t\gg 0$.
	Thus, $\operatorname{Hom}(G_2[t], B)\cong 0$ for $t\gg 0$, and \Cref{lem:boundedness_via_coaisle} implies $B\in D^+_{\operatorname{qc}}(Y_2)$.
	Therefore, $B\in D^b_{\operatorname{coh}}(Y_2)$, and so $\Phi_K (D^b_{\operatorname{coh}}(Y_1))\subseteq D^b_{\operatorname{coh}}(Y_2)$.
	Hence, \Cref{cor:preservation} implies that $K$ is relatively perfect over each $Y_i$.
\end{proof}
```

### Lem 2.8 (`lem:factor_residual_gerbes`) — Hypotheses can be weakened; alternative proof

* "Decent" can be dropped: it is needed only for the residual space, which the proof below does not use.
* Shorter proof: with $|X|$ defined as field-valued points modulo common extension (Stacks 03BT, 03BU), $[t]\in t(\operatorname{Spec}(k))$ holds by the definition of $|t|$, so $t(\operatorname{Spec}(k))=p$ gives $[t]=p$ directly, without $Z_p$ (Stacks 06QZ, 06R0, 0H1T).

Replacement statement:

```latex
\begin{lemma}
	\label{lem:factor_residual_gerbes}
	Let $X$ be an algebraic space.
	If $t\colon \operatorname{Spec}(k) \to X$ is a morphism from a field such that $t(\operatorname{Spec}(k))=p$, then $t$ represents $p$ (see \cite[\href{https://stacks.math.columbia.edu/tag/03BT}{Tag 03BT}]{StacksProject}).
\end{lemma}
```

Replacement proof:

```latex
\begin{proof}
	Recall that $|X|$ is the set of morphisms from spectra of fields to $X$ modulo the equivalence relation generated by having a common extension, and that $|t|\colon |\operatorname{Spec}(k)|\to |X|$ sends the class of $y\colon \operatorname{Spec}(K) \to \operatorname{Spec}(k)$ to the class of $t\circ y$ \cite[\href{https://stacks.math.columbia.edu/tag/03BT}{Tags 03BT} and \href{https://stacks.math.columbia.edu/tag/03BU}{03BU}]{StacksProject}.
	The space $|\operatorname{Spec}(k)|$ is a single point, the class of the identity of $\operatorname{Spec}(k)$.
	Hence, $t(\operatorname{Spec}(k))$ consists of the class of $t\circ \operatorname{id}_{\operatorname{Spec}(k)} = t$.
	As $t(\operatorname{Spec}(k))=p$, the class of $t$ is $p$; that is, $t$ represents $p$.
\end{proof}
```

### Lem 2.11 (`lem:internal_hom`) — Please check

Wording to settle. In the last sentence the paper has "$L$ locally bounded below"; what Stacks 0A8A gives, and what was formalized, is $L\in D^+_{\operatorname{qc}}(X)$ (bounded below). The two agree for quasi-compact $X$. Also, the lemma is stated for every algebraic space while the coherator $Q$ is constructed for qcqs $X$; the statement below takes $Q$ to be any right adjoint of the inclusion, which covers every $X$ for which it exists.

Replacement statement:

```latex
\begin{lemma}
	\label{lem:internal_hom}
	Let $X$ be an algebraic space such that $i\colon D_{\operatorname{qc}}(X) \to D(X)$ admits a right adjoint $Q\colon D(X) \to D_{\operatorname{qc}}(X)$ (e.g.\ $X$ quasi-compact quasi-separated).
	For any $E,L\in D_{\operatorname{qc}}(X)$, there is a canonical isomorphism
	\begin{displaymath}
		\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (E,L) \to Q(\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}} (i(E),i(L))),
	\end{displaymath}
	where $\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(E,-)$ is any right adjoint of $(-)\otimes^{\mathbf{L}} E$ on $D_{\operatorname{qc}}(X)$.
	In particular, if $\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}} (i(E),i(L))$ has quasi-coherent cohomology, then
	\begin{displaymath}
		\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (i(E),i(L))
		\cong \operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}} (i(E),i(L)).
	\end{displaymath}
	This happens if $E$ is pseudocoherent and $L\in D^+_{\operatorname{qc}}(X)$, see \cite[\href{https://stacks.math.columbia.edu/tag/0A8A}{Tag 0A8A}]{StacksProject}.
\end{lemma}
```

### Lem 2.13 (`lem:spacey_Lipman_Hashimoto`) — Nothing to change

Nothing to change. Formalized: the adjoint pair of monoidal $\Delta$-pseudofunctors, the closed structure, $\otimes$ and $\mathbf{R}\mathcal{H}om$ as $\Delta$-functors in each variable, compatibility of the tensor–Hom adjunction with shifts. Not formalized: that the associativity, unit and symmetry constraints commute with the shifts (stated one variable at a time and checked on total complexes; not used elsewhere in GL26). It looks obtainable by K-flat descent.

### Lem 2.15 (`lem:zero_object_via_covers`) — Hypotheses can be weakened; alternative proof

* "Quasi-compact and quasi-separated" on $X$ can be dropped, and the last clause needs only that each $H^j(E)$ is quasi-coherent.
* (4) $\Rightarrow$ (1) is Lemma 2.14 itself, since faithfully flat means flat and surjective; composing with an étale presentation is not needed.

Replacement statement:

```latex
\begin{lemma}
	\label{lem:zero_object_via_covers}
	Let $X$ be an algebraic space.
	For any $E\in D_{\operatorname{qc}}(X)$, the following are equivalent:
	\begin{enumerate}
		\item \label{lem:zero_object_via_covers1} $E\cong 0$
		\item \label{lem:zero_object_via_covers2} $\mathbf{L}f^\ast E\cong 0$ for all flat morphisms $f\colon Y \to X$ of algebraic spaces
		\item \label{lem:zero_object_via_covers3} $\mathbf{L}f^\ast E\cong 0$ for some smooth surjective morphism $f\colon Y \to X$ of algebraic spaces
		\item \label{lem:zero_object_via_covers4} there exists a flat surjective morphism $f\colon Y \to X$ of algebraic spaces such that $\mathbf{L}f^\ast E\cong 0$.
	\end{enumerate}
	Moreover, for any $E\in D(X)$, if $\mathcal{H}^j(E)$ is quasi-coherent and $\mathcal{H}^j (\mathbf{L} f^\ast E)\cong 0$ for some $j$, then $\mathcal{H}^j (E)\cong 0$ whenever $f\colon Y \to X$ is faithfully flat.
\end{lemma}
```

Replacement proof:

```latex
\begin{proof}
	It is straightforward to check that $\eqref{lem:zero_object_via_covers1} \implies \eqref{lem:zero_object_via_covers2} \implies \eqref{lem:zero_object_via_covers3} \implies \eqref{lem:zero_object_via_covers4}$.
	We show that $\eqref{lem:zero_object_via_covers4} \implies \eqref{lem:zero_object_via_covers1}$.
	Assume there exists a flat surjective morphism $f\colon Y \to X$ of algebraic spaces such that $\mathbf{L}f^\ast E\cong 0$.
	Then $f$ is faithfully flat, so $E\cong 0$ by \Cref{lem:faithfully_flat_is_conservative}.
	The last claim follows from the fact that $\mathcal{H}^j (\mathbf{L} f^\ast E) \cong f^\ast \mathcal{H}^j (E)$ and \Cref{lem:faithfully_flat_is_conservative}.
\end{proof}
```

### Lem 2.16 (`lem:gortz_wedhorn_internal_hom`) — Hypotheses can be weakened

The lemma holds for every $f\colon Y\to X$ for which the coherators exist; "quasi-compact and quasi-separated" is used only for their existence.

Replacement statement:

```latex
\begin{lemma}
	\label{lem:gortz_wedhorn_internal_hom}
	Let $f\colon Y \to X$ be a morphism of algebraic spaces such that the inclusions $D_{\operatorname{qc}}(X) \to D(X)$ and $D_{\operatorname{qc}}(Y) \to D(Y)$ admit right adjoints (e.g.\ $X$ and $Y$ quasi-compact quasi-separated), and let $\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}$ be as in \Cref{lem:internal_hom}.
	The canonical morphism
	\begin{displaymath}
		\mathbf{L}f^\ast \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(E,G) \to \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(\mathbf{L}f^\ast E, \mathbf{L}f^\ast G)
	\end{displaymath}
	is an isomorphism if any of the following hold:
	\begin{enumerate}
		\item \label{lem:gortz_wedhorn_internal_hom1} $E \in \operatorname{Perf}(X)$ and $G\in D_{\operatorname{qc}}(X)$
		\item \label{lem:gortz_wedhorn_internal_hom2} $E$ is pseudocoherent on $X$, $G \in D_{\operatorname{qc}}^+ (X)$, and $f$ is of finite tor-dimension.
	\end{enumerate}
\end{lemma}
```

### Lem 2.21 (`lem:neeman186`) — Nothing to change

Nothing to change. Cases (2), (3), (4) are formalized. Case (1) ($\rho(f,g)$ invertible on all of $D_{\operatorname{qc}}$ for $f$ of finite Tor dimension) is not, and GL26 never uses it: the lemma is applied in the proof of Lemma 5.15 and in the example-claim `cmp:ex:unit`, both times on $D^+_{\operatorname{qc}}$. It looks obtainable from Neeman, arXiv:1406.7599, Prop. 9.12 (i) via his Theorem 6.10.

### Lem 2.23 (`lem:neeman188`) — Please check

One point of wording, otherwise nothing to change.
* In the second part, case (1), the formalization assumes $f$ **perfect** where the paper says **of finite Tor dimension**. For $f$ of finite type with locally Noetherian target the two agree (Stacks 068B); that equivalence was not formalized. If you want the statement to be literally what is proved, write "perfect"; otherwise add the reference to 068B.
* What is formalized: second part, case (1), for flat $v$; second part, case (2), for $v$ étale quasi-affine or a quasi-compact open immersion; first part, case (2), for $v$ étale quasi-affine or open. These cover every use in GL26 (proofs of Lemmas 5.15 and 9.1).
* Not formalized, and not used in GL26: first part, case (1); case (2) of either part for flat $v$ that is neither étale nor an open immersion.

### Lem 2.24 (`lem:neeman189`) — Hypotheses can be weakened

* The lemma holds for any $f$ satisfying the hypotheses of Stacks 0E55 ($Y$ quasi-compact quasi-separated, $X$ quasi-separated), not only for 1-morphisms of $(\mathrm{Sp}/S)_{\mathrm{Noeth,sep,fp}}$.
* The last clause ($\sigma(f,E,G)$ invertible for all $E,G$ when $f$ is of finite Tor dimension) is not formalized; GL26 does not cite Lemma 2.24 elsewhere.

Replacement statement:

```latex
\begin{lemma}
	\label{lem:neeman189}
	Let $f\colon Y \to X$ be a morphism of algebraic spaces with $Y$ quasi-compact quasi-separated and $X$ quasi-separated.
	Choose $E,G\in D_{\operatorname{qc}}(X)$.
	There exists a bifunctorial morphism
	\begin{displaymath}
		\chi(f,E,G)\colon \mathbf{L}f^\ast E \otimes^{\mathbf{L}} f^\times G \to f^\times (E\otimes^{\mathbf{L}} G),
	\end{displaymath}
	which is an isomorphism if $E$ is perfect.
	If moreover $f$ is a $1$-morphism in $(\operatorname{Sp}/S)_{Noeth,sep,fp}$, there exists a bifunctorial morphism
	\begin{displaymath}
		\sigma(f,E,G)\colon \mathbf{L}f^\ast E \otimes^{\mathbf{L}} f^! G \to f^! (E\otimes^{\mathbf{L}} G).
	\end{displaymath}
	If $E$ is perfect, then $\sigma(f,E,G)$ is an isomorphism.
	If $f$ is of finite tor-dimension (e.g.\ flat), then $\sigma(f,E,G)$ is an isomorphism.
\end{lemma}
```

### Lem 2.25 (`lem:funct_on_kernel`) — Hypotheses can be weakened

Only "$f$ proper" is needed (the proof uses that $f$ is separated). "$S$, $Y$ Noetherian" and "$f$ flat" can be dropped.

Replacement statement:

```latex
\begin{lemma}
	\label{lem:funct_on_kernel}
	Let $f\colon Y \to S$ be a proper morphism of algebraic spaces.
	Write $\Delta\colon Y \to Y\times_S Y$ for the diagonal morphism.
	Then
	\begin{displaymath}
		\Phi_{\mathbf{R}\Delta_\ast \mathcal{O}_Y}\cong \operatorname{id}_{D_{\operatorname{qc}}(Y)}.
	\end{displaymath}
\end{lemma}
```

### Lem 2.26 (`lem:convolution`) — Hypotheses can be weakened

Only "$f_1$ proper and flat" and "$f_2$ proper" are needed; $f_3$ can be any morphism, $f_2$ need not be flat, and the spaces need not be Noetherian.

Replacement statement:

```latex
\begin{lemma}
	\label{lem:convolution}
	Let $f_i\colon Y_i \to S$, $i=1,2,3$, be morphisms of algebraic spaces with $f_1$ proper and flat and $f_2$ proper.
	Let $K_i\in D_{\operatorname{qc}}(Y_i\times_S Y_{i+1})$, for $i=1,2$, and let $K_2\star K_1$ be as above.
	Then there exists an isomorphism on $D_{\operatorname{qc}}$
	\begin{displaymath}
		\Phi_{K_2} \circ \Phi_{K_1}\cong \Phi_{K_2 \star K_1}.
	\end{displaymath}
\end{lemma}
```

### Lem 3.1 (`lem:23`) — Hypotheses can be weakened

$X$ quasi-separated suffices; quasi-compactness can be dropped.

Replacement statement:

```latex
\begin{lemma}
	\label{lem:23}
	Let $X$ be a quasi-separated algebraic space.
	Then $\mathbf{R}i_\ast E\in D^b_{\operatorname{qc}}(X)$ for all $E\in D^b_{\operatorname{qc}}(\operatorname{Spec}(k))$ where $i\colon \operatorname{Spec}(k) \to X$ represents some $p\in |X|$.
\end{lemma}
```

### Lem 3.2 (`lem:quasi-affine_is_conservative`) — Hypotheses can be weakened

$X$ quasi-separated suffices; quasi-compactness can be dropped.

Replacement statement:

```latex
\begin{lemma}
	\label{lem:quasi-affine_is_conservative}
	Let $f\colon Y \to X$ be a quasi-affine morphism of algebraic spaces with $Y$ quasi-compact quasi-separated and $X$ quasi-separated.
	Then $\mathbf{R}f_\ast\colon D_{\operatorname{qc}}(Y) \to D_{\operatorname{qc}}(X)$ is conservative (i.e.\ $\mathbf{R}f_\ast E \cong 0$ implies $E\cong 0$).
\end{lemma}
```

### Lem 3.3 (`lem:34`) — Hypotheses can be weakened

$X$ quasi-separated suffices; quasi-compactness can be dropped.

Replacement statement:

```latex
\begin{lemma}
	\label{lem:34}
	Let $X$ be a quasi-separated algebraic space.
	Suppose $i\colon \operatorname{Spec}(k) \to X$ represents some $p\in |X|$.
	If $E\otimes^{\mathbf{L}} \mathbf{R} i_\ast \mathcal{O}_{\operatorname{Spec}(k)} \in D^b_{\operatorname{qc}}(X)$, then $\mathbf{L}i^\ast E\in D^b_{\operatorname{qc}}(\operatorname{Spec}(k))$.
\end{lemma}
```

### Lem 3.4 (`lem:45`) — Hypotheses can be weakened; alternative proof

* Quasi-separatedness of $X$ can be dropped.
* The lemma follows from Proposition 3.12 ((4) $\Rightarrow$ (1), then (1) $\Rightarrow$ (5)), which replaces the affine-local argument. (Check that this does not create a circularity with your proof of Proposition 3.12; in the formalization it does not.)

Replacement statement:

```latex
\begin{lemma}
	\label{lem:45}
	Let $X$ be a quasi-compact algebraic space.
	Choose $E\in D^b_{\operatorname{qc}}(X)$ pseudocoherent.
	If $\mathbf{L}i^\ast E\in D^b_{\operatorname{qc}}(\operatorname{Spec}(k))$ for all $i\colon \operatorname{Spec}(k) \to X$ that represents any $p\in |X|$, then $\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}(E,A)\in D^b_{\operatorname{qc}}(X)$ for all $A\in D^b_{\operatorname{qc}}(X)$.
\end{lemma}
```

Replacement proof:

```latex
\begin{proof}
	We first show that $E$ is perfect.
	Consider an \'{e}tale presentation $s\colon U \to X$ from an affine scheme $U=\operatorname{Spec}(R)$.
	Then $\mathbf{L}s^\ast E$ corresponds to a pseudocoherent object $P\in D(R)$ (e.g.\ apply \cite[\href{https://stacks.math.columbia.edu/tag/071Q}{Tags 071Q}, \href{https://stacks.math.columbia.edu/tag/08GH}{08GH}, \href{https://stacks.math.columbia.edu/tag/08HG}{08HG}, and \href{https://stacks.math.columbia.edu/tag/08JP}{08JP}]{StacksProject}).
	Since $s$ is flat, $\mathcal{H}^j (\mathbf{L}s^\ast E)\cong s^\ast \mathcal{H}^j (E)$ for all $j\in \mathbb{Z}$, and so $P$ is bounded below because $E$ is.
	Observe that for any $q\in U$, with the canonical morphism $i\colon \operatorname{Spec}(\kappa(q)) \to U$, the object $P\otimes^{\mathbf{L}}_R \kappa(q)$ corresponds to $\mathbf{L}(s\circ i)^\ast E$, and the hypothesis says $\mathbf{L}(s\circ i)^\ast E \in D^b_{\operatorname{qc}}(\operatorname{Spec}(\kappa(q)))$.
	In particular, the cohomology of $P\otimes^{\mathbf{L}}_R \kappa(q)$ vanishes in all sufficiently low degrees, for every prime $q$ of $R$.
	As $P$ is pseudocoherent and bounded below, \cite[\href{https://stacks.math.columbia.edu/tag/068W}{Tag 068W}]{StacksProject} shows that $P$ is perfect.
	Hence, $\mathbf{L}s^\ast E$ is perfect, and so $E$ is perfect by \Cref{lem:perf_pullback_characterize}.

	Let $A\in D^b_{\operatorname{qc}}(X)$.
	Set $E^\vee := \operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}(E,\mathcal{O}_X)$.
	Since $E$ is perfect, $E^\vee$ is perfect and $\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}(E,A)\cong E^\vee \otimes^{\mathbf{L}} A$ \cite[\href{https://stacks.math.columbia.edu/tag/08JJ}{Tag 08JJ}]{StacksProject}.
	By \Cref{prop:perfectness} (specifically, $\eqref{prop:perfectness1} \implies \eqref{prop:perfectness2}$, whose proof does not use \Cref{lem:45}) applied to $E^\vee$, we have $E^\vee \otimes^{\mathbf{L}} A\in D^b_{\operatorname{qc}}(X)$.
	It follows that $\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}} (E,A) \in D^b_{\operatorname{qc}}(X)$.
	Thus, \Cref{lem:internal_hom} shows that $\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (E,A)\cong \operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}} (E,A)$, which completes the proof.
\end{proof}
```

### Lem 3.5 (`lem:perf_pullback_characterize`) — Hypotheses can be weakened

"$\mathbf{L}s^\ast E$ perfect $\Rightarrow$ $E$ perfect" holds for every étale surjective $s$ and every algebraic space $X$; qcqs is used only to produce an étale presentation.

Replacement statement:

```latex
\begin{lemma}
	\label{lem:perf_pullback_characterize}
	Let $X$ be a quasi-compact quasi-separated algebraic space.
	Then $E\in D(X)$ is perfect if, and only if, there exists an \'{e}tale presentation $s\colon U \to X$ such that $\mathbf{L}s^\ast E$ is perfect in $D(U)$.
	Moreover, for any algebraic space $X$, any \'{e}tale surjective morphism $s\colon U \to X$ of algebraic spaces and any $E\in D(X)$, if $\mathbf{L}s^\ast E$ is perfect in $D(U)$, then $E$ is perfect.
\end{lemma}
```

### Lem 3.7 (`lem:pseudocoherence_affine_faithfully_flat_cover`) — Hypotheses can be weakened; alternative proof

* The first claim holds for every morphism $f$ of algebraic spaces and every $E\in D(\mathcal{O}_X)$ (Stacks 08H4, 08H6); "Noetherian" and "$E\in D_{\operatorname{qc}}$" can be dropped. The converse for pseudo-coherence needs only $f$ flat, surjective and quasi-compact.
* The converse can be proved by fpqc descent of $m$-pseudo-coherence (Stacks 0DL1 along the one-member covering $f$, 03MQ) with 08FU (2), with no reduction to schemes and no Görtz–Wedhorn Prop. 22.52.

Replacement statement:

```latex
\begin{lemma}
	\label{lem:pseudocoherence_affine_faithfully_flat_cover}
	Let $f\colon Y \to X$ be a morphism of algebraic spaces and $E\in D(X)$.
	If $E$ is pseudocoherent (resp.\ $\operatorname{Perf}(X)$), then $\mathbf{L}f^\ast E$ is pseudocoherent (resp.\ $\mathbf{L}f^\ast E\in \operatorname{Perf}(Y)$).
	Additionally, if $E\in D_{\operatorname{qc}}(X)$ and $f$ is flat, surjective and quasi-compact, then $E$ is pseudocoherent whenever $\mathbf{L}f^\ast E$ is pseudocoherent; if moreover $X$ and $Y$ are Noetherian, then $E\in \operatorname{Perf}(X)$ whenever $\mathbf{L}f^\ast E\in \operatorname{Perf}(Y)$.
\end{lemma}
```

Replacement proof:

```latex
\begin{proof}
	The first claim follows from \cite[\href{https://stacks.math.columbia.edu/tag/08H4}{Tags 08H4} and \href{https://stacks.math.columbia.edu/tag/08H6}{08H6}]{StacksProject}.

	Assume $f$ is faithfully flat and $\mathbf{L}f^\ast E$ is pseudocoherent.
	Since $Y$ is quasi-compact and $X$ is quasi-separated, $f$ is quasi-compact \cite[\href{https://stacks.math.columbia.edu/tag/073B}{Tag 073B}]{StacksProject}.
	Hence, $\{f\colon Y \to X\}$ is an fpqc covering \cite[\href{https://stacks.math.columbia.edu/tag/03MQ}{Tag 03MQ}]{StacksProject}.
	Let $m\in \mathbb{Z}$.
	Since $\mathbf{L}f^\ast E$ is pseudocoherent, it is $m$-pseudocoherent \cite[\href{https://stacks.math.columbia.edu/tag/08FU}{Tag 08FU}]{StacksProject}.
	As $E\in D_{\operatorname{qc}}(X)$, \cite[\href{https://stacks.math.columbia.edu/tag/0DL1}{Tag 0DL1}]{StacksProject} implies $E$ is $m$-pseudocoherent.
	As $m$ was arbitrary, $E$ is pseudocoherent \cite[\href{https://stacks.math.columbia.edu/tag/08FU}{Tag 08FU}]{StacksProject}.

	Assume $f$ is faithfully flat and $\mathbf{L}f^\ast E$ is perfect.
	Choose any \'{e}tale morphism $s\colon U \to X$ from a scheme.
	Consider the fibered square
	\begin{displaymath}
		% https://q.uiver.app/#q=WzAsNCxbMSwwLCJVIl0sWzEsMSwiWC4iXSxbMCwxLCJZIl0sWzAsMCwiWVxcdGltZXNfWCBVIl0sWzAsMSwicyJdLFsyLDEsImYiLDJdLFszLDIsInNeXFxwcmltZSIsMl0sWzMsMCwiZl5cXHByaW1lIl1d
		\begin{tikzcd}
			{Y\times_X U} & U \\
			Y & {X.}
			\arrow["{f^\prime}", from=1-1, to=1-2]
			\arrow["{s^\prime}"', from=1-1, to=2-1]
			\arrow["s", from=1-2, to=2-2]
			\arrow["f"', from=2-1, to=2-2]
		\end{tikzcd}
	\end{displaymath}
	Let $t\colon V \to Y\times_X U$ be an \'{e}tale presentation.
	By the first claim, $\mathbf{L}(f\circ s^\prime \circ t)^\ast E$ is perfect.
	Hence, $\mathbf{L}(f^\prime \circ t)^\ast \mathbf{L}s^\ast E$ is perfect.
	By \cite[Proposition 22.52]{Gortz/Wedhorn:2023}, $\mathbf{L}s^\ast E$ is perfect.
	Then \cite[\href{https://stacks.math.columbia.edu/tag/08FU}{Tag 08FU}]{StacksProject} implies $E$ is perfect.
\end{proof}
```

### Lem 3.8 (`lem:pullback_is_perfect_iff_for_some_or_all_in_equivalence_class`) — Hypotheses can be weakened

"Quasi-compact and quasi-separated" on $X$ can be dropped.

Replacement statement:

```latex
\begin{lemma}
	\label{lem:pullback_is_perfect_iff_for_some_or_all_in_equivalence_class}
	Let $X$ be an algebraic space.
	Fix $p\in |X|$.
	For any pseudocoherent complex $E$ on $X$, the following are equivalent:
	\begin{enumerate}
		\item \label{lem:pullback_is_perfect_iff_for_some_or_all_in_equivalence_class1} $\mathbf{L}i^\ast E\in D^b_{\operatorname{coh}}(k)$ for some $i\colon \operatorname{Spec}(k) \to X$ that represents $p$
		\item \label{lem:pullback_is_perfect_iff_for_some_or_all_in_equivalence_class2} $\mathbf{L}t^\ast E\in D^b_{\operatorname{coh}}(L)$ for any $t\colon \operatorname{Spec}(L) \to X$ that represents $p$.
	\end{enumerate}
\end{lemma}
```

### Lem 3.9 (`lem:pullback_is_perfect_iff_closed_pt`) — Hypotheses can be weakened

Closedness of $p$ is not used: (2) $\Rightarrow$ (1) is trivial and (1) $\Rightarrow$ (2) holds for every $p\in|X|$. Closedness matters only in Proposition 3.12.

Replacement statement:

```latex
\begin{lemma}
	\label{lem:pullback_is_perfect_iff_closed_pt}
	Let $X$ be a quasi-compact quasi-separated algebraic space.
	Let $p\in |X|$.
	For any $E\in D^b_{\operatorname{qc}}(X)$ pseudocoherent, the following are equivalent:
	\begin{enumerate}
		\item \label{lem:pullback_is_perfect_iff_closed_pt1} $\mathbf{L}i^\ast E\in D^b_{\operatorname{coh}}(k)$ for some $i\colon \operatorname{Spec}(k) \to X$ that represents $p$
		\item \label{lem:pullback_is_perfect_iff_closed_pt2} $\mathbf{L}t^\ast E\in D^b_{\operatorname{coh}}(L)$ for any $t\colon \operatorname{Spec}(L) \to X$ that represents a $q\in |X|$ which is a generalization of $p$ (i.e.\ $p\in \overline{\{q\}}$).
	\end{enumerate}
\end{lemma}
```

### Prop 3.12 (`prop:perfectness`) — Hypotheses can be weakened

$X$ quasi-compact suffices; quasi-separatedness can be dropped.

Replacement statement:

```latex
\begin{proposition}
	\label{prop:perfectness}
	Let $X$ be a quasi-compact quasi-separated algebraic space.
	For any $E\in D^b_{\operatorname{qc}}(X)$ pseudocoherent, the following are equivalent:
	\begin{enumerate}
		\item \label{prop:perfectness1} $E$ is perfect
		\item \label{prop:perfectness2} $E$ has finite flat dimension
		\item \label{prop:perfectness3} $E\otimes^{\mathbf{L}} \mathbf{R} i_\ast \mathcal{O}_{\operatorname{Spec}(k)} \in D^b_{\operatorname{qc}}(X)$ for all $i\colon \operatorname{Spec}(k) \to X$ that represents any $p\in |X|$
		\item \label{prop:perfectness4} $\mathbf{L}i^\ast E\in D^b_{\operatorname{qc}}(\operatorname{Spec}(k))$ for all $i\colon \operatorname{Spec}(k) \to X$ that represents any $p\in |X|$
		\item \label{prop:perfectness4_some} for any $p\in |X|$ there exists a representative  $i\colon \operatorname{Spec}(k) \to X$ such that $\mathbf{L}i^\ast E\in D^b_{\operatorname{qc}}(\operatorname{Spec}(k))$
		\item \label{prop:perfectness4_any_closed} $\mathbf{L}i^\ast E\in D^b_{\operatorname{qc}}(\operatorname{Spec}(k))$ for any $i\colon \operatorname{Spec}(k) \to X$ that represents any closed $p\in |X|$
		\item \label{prop:perfectness4_some_closed} for any closed $p\in |X|$  there exists a representative $i\colon \operatorname{Spec}(k) \to X$ such that $\mathbf{L}i^\ast E\in D^b_{\operatorname{qc}}(\operatorname{Spec}(k))$
		\item \label{prop:perfectness5} $\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(E,A)\in D^b_{\operatorname{qc}}(X)$ for all $A\in D^b_{\operatorname{qc}}(X)$
		\item \label{prop:perfectness6} $\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(E, \mathbf{R} i_\ast \mathcal{O}_{\operatorname{Spec}(k)})\in D^b_{\operatorname{qc}}(X)$ for all $i\colon \operatorname{Spec}(k) \to X$ that represents any $p\in |X|$.
	\end{enumerate}
	Moreover, $\eqref{prop:perfectness4} \implies \eqref{prop:perfectness1}$ holds for every quasi-compact algebraic space $X$ and every pseudocoherent $E\in D^b_{\operatorname{qc}}(X)$.
\end{proposition}
```

### Lem 4.3 (`lem:finite_coh_dim_implies_restriction_to_bounded`) — Hypotheses can be weakened

It suffices that $f$ is quasi-compact and quasi-separated and $X$ is quasi-compact; "a morphism of qcqs algebraic spaces" is a special case (Stacks 073B).

Replacement statement:

```latex
\begin{lemma}
	\label{lem:finite_coh_dim_implies_restriction_to_bounded}
	Let $f\colon Y \to X$ be a quasi-compact quasi-separated morphism of algebraic spaces with $X$ quasi-compact.
	Then $\mathbf{R}f_\ast D^b_{\operatorname{qc}}(Y)\subseteq D^b_{\operatorname{qc}}(X)$.
\end{lemma}
```

### Prop 4.6 (`prop:relative_perfect_smooth_locality_descent`) — Hypotheses can be weakened

"Quasi-compact quasi-separated" on $Y$ and $X$ can be dropped.

Replacement statement:

```latex
\begin{proposition}
	\label{prop:relative_perfect_smooth_locality_descent}
	Let $f\colon Y \to X$ be a morphism of algebraic spaces, with relative perfectness defined as in \Cref{def:relative_perf_stacks}.
	Suppose that $s\colon U \to X$ is a flat surjective morphism of algebraic spaces.
	Consider the fibered square
	\begin{displaymath}
		% https://q.uiver.app/#q=WzAsNCxbMSwwLCJcXG1hdGhjYWx7VX0iXSxbMSwxLCJcXG1hdGhjYWx7WH0uIl0sWzAsMCwiXFxtYXRoY2Fse1l9XFx0aW1lc197XFxtYXRoY2Fse1h9fSBcXG1hdGhjYWx7VX0iXSxbMCwxLCJcXG1hdGhjYWx7WX0iXSxbMCwxLCJzIl0sWzIsMCwiZl5cXHByaW1lIl0sWzIsMywic15cXHByaW1lIiwyXSxbMywxLCJmIiwyXV0=
		\begin{tikzcd}
			{Y\times_{X} U} & {U} \\
			{Y} & {X.}
			\arrow["{f^\prime}", from=1-1, to=1-2]
			\arrow["{s^\prime}"', from=1-1, to=2-1]
			\arrow["s", from=1-2, to=2-2]
			\arrow["f"', from=2-1, to=2-2]
		\end{tikzcd}
	\end{displaymath}
	If $\mathbf{L}(s^\prime)^\ast E$ is $f^\prime$-perfect where $E\in D_{\operatorname{qc}}(Y)$, then $E$ is $f$-perfect.
\end{proposition}
```

### Cor 4.7 (`cor:smooth_locally_f_perfect_implies_f_perfect`) — Hypotheses can be weakened

$Y$ quasi-compact suffices.

Replacement statement:

```latex
\begin{corollary}
	\label{cor:smooth_locally_f_perfect_implies_f_perfect}
	Let $f\colon Y \to X$ be a morphism of algebraic spaces with $X$ quasi-compact quasi-separated and $Y$ quasi-compact, with relative perfectness defined as in \Cref{def:relative_perf_stacks}.
	Choose $E\in D_{\operatorname{qc}}(Y)$.
	Assume $\mathbf{L}q^\ast E$ is $g$-perfect for every commutative diagram
	\begin{displaymath}
		% https://q.uiver.app/#q=WzAsNCxbMCwwLCJWIl0sWzAsMSwiXFxtYXRoY2Fse1l9Il0sWzEsMCwiVSJdLFsxLDEsIlxcbWF0aGNhbHtYfSJdLFswLDEsInEiLDJdLFsyLDMsInAiXSxbMSwzLCJmIiwyXSxbMCwyLCJnIl1d
		\begin{tikzcd}
			V & U \\
			{Y} & {X}
			\arrow["g", from=1-1, to=1-2]
			\arrow["q"', from=1-1, to=2-1]
			\arrow["p", from=1-2, to=2-2]
			\arrow["f"', from=2-1, to=2-2]
		\end{tikzcd}
	\end{displaymath}
	where $p$ and $q$ are flat surjective morphisms from quasi-compact quasi-separated schemes.
	Then $E$ is $f$-perfect.
\end{corollary}
```

### Thm 4.8 (`thm:relative_perf_iff_smooth_locally`) — Hypotheses can be weakened; alternative proof

* $Y$ quasi-compact suffices.
* "$\Rightarrow$" can be done without the intermediate space $Y\times_X U$: take an affine étale chart $s\colon U^\prime\to U$, apply Proposition 4.5 to $u=p\circ s$, and descend along the étale surjection $V\times_U U^\prime\to V$.

Replacement statement:

```latex
\begin{theorem}
	\label{thm:relative_perf_iff_smooth_locally}
	Let $X$ be a quasi-compact quasi-separated algebraic space.
	Consider a quasi-compact quasi-separated morphism $f\colon Y \to X$ of algebraic spaces.
	Then $E\in D_{\operatorname{qc}}(Y)$ is $f$-perfect if, and only if, $\mathbf{L}q^\ast E$ is $g$-perfect for every commutative diagram
	\begin{displaymath}
		% https://q.uiver.app/#q=WzAsNCxbMCwwLCJWIl0sWzAsMSwiXFxtYXRoY2Fse1l9Il0sWzEsMCwiVSJdLFsxLDEsIlxcbWF0aGNhbHtYfSJdLFswLDEsInEiLDJdLFsyLDMsInAiXSxbMSwzLCJmIiwyXSxbMCwyLCJnIl1d
		\begin{tikzcd}
			V & U \\
			{Y} & {X}
			\arrow["g", from=1-1, to=1-2]
			\arrow["q"', from=1-1, to=2-1]
			\arrow["p", from=1-2, to=2-2]
			\arrow["f"', from=2-1, to=2-2]
		\end{tikzcd}
	\end{displaymath}
	where $p$ and $q$ are \'{e}tale surjective morphisms from quasi-compact quasi-separated schemes.
	Moreover, the ``if'' direction holds for any morphism $f\colon Y \to X$ of algebraic spaces with $Y$ quasi-compact, with relative perfectness defined as in \Cref{def:relative_perf_stacks}.
\end{theorem}
```

Replacement proof:

```latex
\begin{proof}
	In both cases, $E$ has bounded cohomology, and so we can impose this without loss of generality in the proof.
	First, let $E\in D^b_{\operatorname{qc}}(Y)$ be $f$-perfect.
	Form a commutative diagram
	\begin{displaymath}
		% https://q.uiver.app/#q=WzAsNCxbMCwwLCJWIl0sWzAsMSwiXFxtYXRoY2Fse1l9Il0sWzEsMCwiVSJdLFsxLDEsIlxcbWF0aGNhbHtYfSJdLFswLDEsInEiLDJdLFsyLDMsInAiXSxbMSwzLCJmIiwyXSxbMCwyLCJnIl1d
		\begin{tikzcd}
			V & U \\
			{Y} & {X}
			\arrow["g", from=1-1, to=1-2]
			\arrow["q"', from=1-1, to=2-1]
			\arrow["p", from=1-2, to=2-2]
			\arrow["f"', from=2-1, to=2-2]
		\end{tikzcd}
	\end{displaymath}
	where $p$ and $q$ are \'{e}tale surjective morphisms from quasi-compact quasi-separated schemes.
	Choose $s\colon U^\prime \to U$ an \'{e}tale presentation from an affine scheme.
	We show that $\mathbf{L}q^\ast E$ is $g$-perfect.
	Consider the fibered squares
	\begin{displaymath}
		\begin{tikzcd}
			{Y\times_{X} U^\prime} & {U^\prime} \\
			{Y} & {X}
			\arrow["{f^{\prime\prime}}", from=1-1, to=1-2]
			\arrow["{p^{\prime\prime}}"', from=1-1, to=2-1]
			\arrow["{p\circ s}", from=1-2, to=2-2]
			\arrow["f"', from=2-1, to=2-2]
		\end{tikzcd}
		\qquad \textrm{and} \qquad
		\begin{tikzcd}
			{V^\prime := V\times_{U} U^\prime} & {U^\prime} \\
			{V} & {U.}
			\arrow["{g^\prime}", from=1-1, to=1-2]
			\arrow["{v}"', from=1-1, to=2-1]
			\arrow["s", from=1-2, to=2-2]
			\arrow["g"', from=2-1, to=2-2]
		\end{tikzcd}
	\end{displaymath}
	By \Cref{lem:quasi_affine_diagonal}, $p\circ s$ is quasi-affine.
	Moreover, as $p\circ s$ is flat,
	\Cref{prop:relative_perfect_smooth_locality_ascent} implies that $\mathbf{L}(p^{\prime\prime})^\ast E$ is $f^{\prime\prime}$-perfect.
	Since $f\circ q\circ v = p\circ g\circ v = p\circ s\circ g^\prime$, there is a morphism $k\colon V^\prime \to Y\times_{X} U^\prime$ with $p^{\prime\prime}\circ k = q\circ v$ and $f^{\prime\prime}\circ k = g^\prime$.
	By base change, $v$ and $p^{\prime\prime}$ are \'{e}tale, and so $q\circ v$ is \'{e}tale.
	Hence, $k$ is \'{e}tale \cite[\href{https://stacks.math.columbia.edu/tag/05W3}{Tag 05W3}]{StacksProject}; in particular, $k$ is flat.
	For any $A\in D^b_{\operatorname{qc}}(U^\prime)$, we have
	\begin{displaymath}
		\mathbf{L}k^\ast \mathbf{L}(p^{\prime\prime})^\ast E \otimes^{\mathbf{L}} \mathbf{L}(g^\prime)^\ast A \cong \mathbf{L}k^\ast (\mathbf{L}(p^{\prime\prime})^\ast E \otimes^{\mathbf{L}} \mathbf{L}(f^{\prime\prime})^\ast A) \in D^b_{\operatorname{qc}}(V^\prime),
	\end{displaymath}
	because $\mathbf{L}k^\ast$ sends $D^b_{\operatorname{qc}}(Y\times_{X} U^\prime)$ to $D^b_{\operatorname{qc}}(V^\prime)$ as $k$ is flat.
	Thus, $\mathbf{L}v^\ast \mathbf{L}q^\ast E \cong \mathbf{L}k^\ast \mathbf{L}(p^{\prime\prime})^\ast E$ is $g^\prime$-perfect.
	As $s$ is flat and surjective, \Cref{prop:relative_perfect_smooth_locality_descent} applied to $g$ and $s$ shows $\mathbf{L}q^\ast E$ is $g$-perfect, which shows the desired claim.
	The converse direction follows from \Cref{cor:smooth_locally_f_perfect_implies_f_perfect}.
\end{proof}
```

### Lem 5.3 (`lem:quasi-perfect_bounded`) — Hypotheses can be weakened

The second claim holds with $\mathcal{O}_X$ replaced by any $P\in D^b_{\operatorname{qc}}(X)$: $\mathbf{R}\mathcal{H}om(E,f^\times P)\in D^b_{\operatorname{qc}}(Y)$ for $E$ pseudo-coherent.

Replacement statement:

```latex
\begin{lemma}
	\label{lem:quasi-perfect_bounded}
	Let $f\colon Y \to X$ be a morphism of quasi-compact quasi-separated algebraic spaces.
	If $E$ is $f$-quasi-perfect, then $E\otimes^{\mathbf{L}} Q$ is $f$-quasi-perfect for all $Q\in \operatorname{Perf}(Y)$.
	Moreover, if $E$ is pseudocoherent, then $\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}(E, f^\times P)\in D^b_{\operatorname{qc}}(Y)$ for all $P\in D^b_{\operatorname{qc}}(X)$.
	Lastly, if $f^\times \mathcal{O}_X$ has coherent cohomology and $Y$ is Noetherian, then $\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}(E, f^\times \mathcal{O}_X)$ is pseudocoherent (and hence, is in $D^b_{\operatorname{coh}}(Y)$).
\end{lemma}
```

### Lem 5.4 (`lem:neeman2023cor5_10`) — Alternative proof

Lemma 2.19 can be avoided: choose the étale cover $s\colon U\to Y_1$ so that $U\to T$ is quasi-affine directly (an affine étale $V\to T$ is quasi-affine by Zariski's main theorem, Stacks 082J, and $U$ is an affine étale cover of $Y_1\times_T V$); then Lemma 3.2 applies through the factorization of Stacks 081X, 086S.

Replacement proof:

```latex
\begin{proof}
	[Proof of \Cref{lem:neeman2023cor5_10}]
	Since $\mathbf{L}g_1^\ast P_1 \otimes^{\mathbf{L}} \mathbf{L}g_2^\ast P_2$ is perfect, it is compact.
	Let $E\in D_{\operatorname{qc}}(Y_1\times_S Y_2)$ satisfy for all $n\in \mathbb{Z}$,
	\begin{displaymath}
		\operatorname{Hom}(\mathbf{L}g_1^\ast P_1 \otimes^{\mathbf{L}} \mathbf{L}g_2^\ast P_2 [n] , E)\cong 0.
	\end{displaymath}
	By tensor--Hom adjunction, and using that $P_1$ compactly generates $D_{\operatorname{qc}}(Y_1)$,
	\begin{displaymath}
		\mathbf{R}(g_1)_\ast
		\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}
		(\mathbf{L}g_2^\ast P_2,E)\cong 0.
	\end{displaymath}
	Choose an \'{e}tale surjection $v\colon V \to S$ with $V$ affine.
	As $V$ is quasi-compact and $S$ is quasi-separated, $v$ is quasi-compact \cite[\href{https://stacks.math.columbia.edu/tag/073B}{Tag 073B}]{StacksProject}.
	Moreover, $v$ is separated because $V$ is affine, and $v$ is locally quasi-finite because it is \'{e}tale.
	Hence, $v$ is quasi-affine by Zariski's main theorem \cite[\href{https://stacks.math.columbia.edu/tag/082J}{Tag 082J}]{StacksProject}.
	By base change, the projection $Y_1\times_S V \to Y_1$ is \'{e}tale, surjective and quasi-compact, and so $Y_1\times_S V$ is quasi-compact.
	Choose an \'{e}tale surjection $u\colon U \to Y_1\times_S V$ with $U$ affine, and let $s\colon U \to Y_1$ be the composition of $u$ with the projection $Y_1\times_S V \to Y_1$.
	Then $s$ is an \'{e}tale surjection with $U$ affine, and $f_1\circ s = v\circ w$, where $w\colon U \to V$ is the composition of $u$ with the projection $Y_1\times_S V \to V$.
	As $w$ is a morphism of affine schemes, it is affine, and in particular quasi-affine.
	Thus, $f_1\circ s = v\circ w$ is quasi-affine \cite[\href{https://stacks.math.columbia.edu/tag/03WN}{Tag 03WN}]{StacksProject}.
	Set $t\colon U\times_S Y_2 \to Y_1\times_S Y_2$ to be the base change of $s$. Denote by $h_1$ and $h_2$ respectively the projections from $U\times_S Y_2$ to $U$ and $Y_2$.
	Flat base change and the perfectness of $P_2$ yield
	\begin{displaymath}
		\mathbf{R}(h_1)_\ast
		\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}
		(\mathbf{L}h_2^\ast P_2,\mathbf{L}t^\ast E)
		\cong 0.
	\end{displaymath}
	As $U$ is affine, adjunction yields $\operatorname{Hom} (P_2,\mathbf{R}(h_2)_\ast\mathbf{L}t^\ast E[n])=0$ for every $n\in\mathbb{Z}$.
	Since $P_2$ compactly generates $D_{\operatorname{qc}}(Y_2)$, it follows that $\mathbf{R}(h_2)_\ast\mathbf{L}t^\ast E\cong 0$.
	As $h_2$ is the base change of the quasi-affine morphism $f_1\circ s\colon U \to S$, it is quasi-affine \cite[\href{https://stacks.math.columbia.edu/tag/03WO}{Tag 03WO}]{StacksProject}.
	By \Cref{lem:quasi-affine_is_conservative}, $\mathbf{L}t^\ast E\cong 0$.
	As $t$ is faithfully flat, $E\cong 0$.
\end{proof}
```

### Prop 5.6 (`prop:preservation_of_perfect`) — Please check

A hypothesis to add. The paper assumes only $S$ quasi-compact quasi-separated, but Definition 5.1 defines $f$-quasi-perfectness for morphisms of qcqs spaces, and the proof uses compact generators of $D_{\operatorname{qc}}(Y_i)$ (Stacks 09IY). The statement below assumes $Y_1$, $Y_2$ quasi-compact and quasi-separated; that is what was formalized.

Replacement statement:

```latex
\begin{proposition}
	\label{prop:preservation_of_perfect}
	Let $S$ be a quasi-compact quasi-separated algebraic space.
	Suppose $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ are morphisms of quasi-compact quasi-separated algebraic spaces.
	Denote by $p_i\colon Y_1 \times_{S} Y_2 \to Y_i$ the natural projection. For any $E\in D_{\operatorname{qc}}(Y_1 \times_{S} Y_2)$, the following are equivalent:
	\begin{enumerate}
		\item $E$ is $p_2$-quasi-perfect
		\item $\Phi_E (\operatorname{Perf}(Y_1))\subseteq \operatorname{Perf}(Y_2)$.
	\end{enumerate}
\end{proposition}
```

### Prop 5.12 (`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`) — Hypotheses can be weakened

The statement can say more: not just "there exists an isomorphism", but the canonical morphism $\mathbf{R}\mathcal{H}om(E,f^\times G)\otimes^{\mathbf{L}}\mathbf{L}f^\ast B\to\mathbf{R}\mathcal{H}om(E,f^\times(G\otimes^{\mathbf{L}}B))$ is an isomorphism, naturally in $B$.

Replacement statement:

```latex
\begin{proposition}
	\label{prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor}
	Let $f\colon Y \to X$ be a morphism of quasi-compact quasi-separated algebraic spaces.
	If $E\in D_{\operatorname{qc}}(Y)$ is $f$-quasi-perfect, then for all $G,B\in D_{\operatorname{qc}}(X)$ the canonical morphism
	\begin{displaymath}
		\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (E,f^\times G) \otimes^{\mathbf{L}} \mathbf{L}f^\ast B \to \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (E, f^\times (G\otimes^{\mathbf{L}} B)),
	\end{displaymath}
	which is natural in $B$, is an isomorphism.
\end{proposition}
```

### Lem 5.15 (`lem:upper_shriek_coherent_cohomology`) — Please check

A comment in the source to settle (main.tex l. 2596–2597). At "Applying \Cref{lem:neeman188}, there exists an isomorphism $t_2^!\mathbf{L}t^\ast(f^\prime)^!\mathbf{L}s^\ast E\cong\mathbf{L}t_1^\ast t^!(f^\prime)^!\mathbf{L}s^\ast E$", your comment reads "Use that t and t_i are of finite tor-dimension". That is not needed: $(f^\prime)^!\mathbf{L}s^\ast E$ lies in $D^+_{\operatorname{qc}}$, so case (2) of Lemma 2.23 (first part) applies, here and at l. 2574. The formalization uses case (2); case (1) of the first part is not formalized.

### Prop 5.16 (`prop:ballard_quasi_perfect_involution`) — Hypotheses can be weakened

"$f$ proper", "Noetherian" and "$E$ pseudo-coherent" can be dropped: $f$ a morphism of qcqs algebraic spaces and $E$ $f$-quasi-perfect suffice. The paper's proof uses the extra hypotheses (with Lemmas 5.15, 2.21) only to identify the internal Hom of $D_{\operatorname{qc}}$ with the derived sheaf Hom.

Replacement statement:

```latex
\begin{proposition}
	\label{prop:ballard_quasi_perfect_involution}
	Let $f\colon Y \to X$ be a morphism of algebraic spaces with $Y$ quasi-compact quasi-separated and $X$ quasi-separated, with relative quasi-perfectness defined as in \Cref{def:quasi_perf}.
	If $E\in D_{\operatorname{qc}}(Y)$ is $f$-quasi-perfect, then the canonical morphism
	\begin{displaymath}
		\nu\colon E \to \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (E,f^\times \mathcal{O}_{X}) , f^\times \mathcal{O}_{X})
	\end{displaymath}
	is an isomorphism.
\end{proposition}
```

### Thm 5.18 (`thm:adjoint_dqc_for_f-quasi-perfect`) — Hypotheses can be weakened

"$f$ proper" and "$X$, $Y$ Noetherian" can be dropped: it suffices that $f$ satisfies the hypotheses of Stacks 0E55 ($Y$ qcqs, $X$ quasi-separated) and $X$ is quasi-compact. Pseudo-coherence of $E$ is still used (Lemma 5.10, Lemma 2.11).

Replacement statement:

```latex
\begin{theorem}
	\label{thm:adjoint_dqc_for_f-quasi-perfect}
	Let $f\colon Y \to X$ be a morphism of quasi-compact quasi-separated algebraic spaces.
	If $E\in D_{\operatorname{qc}}(Y)$ is $f$-quasi-perfect and pseudocoherent, then there exists an adjunction
	\begin{displaymath}
		\mathbf{R} f_\ast ( (-) \otimes^{\mathbf{L}} \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(E, f^\times \mathcal{O}_{X}) )\colon D_{\operatorname{qc}}(Y) \leftrightarrows D_{\operatorname{qc}}(X)\colon E \otimes^{\mathbf{L}} \mathbf{L}f^\ast (-).
	\end{displaymath}
\end{theorem}
```

### Prop 6.2 (`prop:stacky_all_coincide`) — Hypotheses can be weakened; alternative proof

* "$\Leftarrow$" does not use properness or Noetherianity (Theorem 5.18 holds for $f$ as in Stacks 0E55).
* The bound $\operatorname{Hom}(G[t],\mathbf{R}f_\ast(A\otimes^{\mathbf{L}}K_0))=0$ for $t\gg0$ can be obtained on $f$ itself, a perfect object being bounded above. The étale presentation, Lemma A.7, Lemma 2.19 and the "similar argument" for $D^-$ are then not needed.

Replacement statement:

```latex
\begin{proposition}
	\label{prop:stacky_all_coincide}
	Let $f\colon Y \to X$ be a proper morphism of Noetherian algebraic spaces.
	Choose $E\in D^-_{\operatorname{coh}}(Y)$.
	Then $E$ is $f$-perfect if, and only if, it is $f$-quasi-perfect.
	In such a case, $E$ has bounded cohomology.
	Moreover, if $f\colon Y \to X$ is any morphism of quasi-compact quasi-separated algebraic spaces and $E\in D_{\operatorname{qc}}(Y)$ is pseudocoherent, bounded above and $f$-quasi-perfect, then $E$ is $f$-perfect.
\end{proposition}
```

Replacement proof:

```latex
\begin{proof}
	The last claim follows from the fact $E$ is pseudocoherent and $f$-perfect. Moreover, \Cref{lem:f_perf_implies_perf_preserved} shows $f$-perfectness implies $f$-quasi-perfectness.
	We check the converse.
	Assume $E$ is $f$-quasi-perfect, and fix $A\in D^b_{\operatorname{qc}}(X)$.
	We show $E\otimes^{\mathbf{L}} \mathbf{L}f^\ast A \in D^b_{\operatorname{qc}}(Y)$.

	As $E\in D^-_{\operatorname{qc}}(Y)$ and $A\in D^-_{\operatorname{qc}}(X)$, we have $\mathbf{L}f^\ast A\in D^-_{\operatorname{qc}}(Y)$, and so $E\otimes^{\mathbf{L}} \mathbf{L}f^\ast A\in D^-_{\operatorname{qc}}(Y)$.

	Let $G$ be a compact generator for $D_{\operatorname{qc}}(Y)$ \cite[\href{https://stacks.math.columbia.edu/tag/09IY}{Tag 09IY}]{StacksProject}, and set $K_0 := \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(E, f^\times \mathcal{O}_X)$.
	Since $E$ is pseudocoherent, \Cref{thm:adjoint_dqc_for_f-quasi-perfect} gives for all $t\in \mathbb{Z}$
	\begin{displaymath}
		\operatorname{Hom} (G [t] , E \otimes^{\mathbf{L}} \mathbf{L}f^\ast A)
		\cong \operatorname{Hom}(\mathbf{R}f_\ast ( G [t] \otimes^{\mathbf{L}} K_0 ) , A)
		\cong \operatorname{Hom}(\mathbf{R}f_\ast ( G \otimes^{\mathbf{L}} K_0 ) [t] , A).
	\end{displaymath}
	By \Cref{lem:Ballard_relative_perf_implies_dual_is_such}, $K_0$ is $f$-quasi-perfect.
	As $G$ is perfect \cite[\href{https://stacks.math.columbia.edu/tag/09M8}{Tag 09M8}]{StacksProject}, it follows that $\mathbf{R}f_\ast ( G \otimes^{\mathbf{L}} K_0 )\in \operatorname{Perf}(X)$.
	Since $X$ is quasi-compact, this perfect complex has bounded cohomology; choose $c\in \mathbb{Z}$ with $\mathbf{R}f_\ast ( G \otimes^{\mathbf{L}} K_0 ) \in D^{\leq c}_{\operatorname{qc}}(X)$.
	Choose $a\in \mathbb{Z}$ with $A\in D^{\geq a}_{\operatorname{qc}}(X)$.
	For $t > c-a$, we have $\mathbf{R}f_\ast ( G \otimes^{\mathbf{L}} K_0 ) [t]\in D^{\leq c-t}_{\operatorname{qc}}(X)$ with $c-t<a$, and so
	\begin{displaymath}
		\operatorname{Hom} (G [t] , E \otimes^{\mathbf{L}} \mathbf{L}f^\ast A) \cong 0.
	\end{displaymath}
	Then \Cref{lem:boundedness_via_coaisle} shows that $E \otimes^{\mathbf{L}} \mathbf{L}f^\ast A\in D^+_{\operatorname{qc}}(Y)$.
	Therefore, $E \otimes^{\mathbf{L}} \mathbf{L}f^\ast A\in D^b_{\operatorname{qc}}(Y)$, which completes the proof.
\end{proof}
```

### Lem 6.7 (`lem:perfect_locus_open`) — Alternative proof

An alternative route (no change needed): work with derived fibres at residue-field points of an affine étale chart and Stacks 0BYP (Letz, Prop. 2.5) in place of the stalks $(\mathbf{L}\pi^\ast E)_u$ and Stacks 068W. The two conditions are equivalent by 068W. No LaTeX prepared.

### Lem 6.10 (`lem:fm_cube_locally_finite_tor_dimension`) — Hypotheses can be weakened; alternative proof

* Only "$f_1$ and $f_2$ flat" is needed; the Noetherian and properness hypotheses of Setup 2.20 are not used.
* Tor independence can be taken as Stacks 08IP on étale local rings, for which a flat morphism is Tor independent of every morphism into its target; the reduction to schemes (08IQ, Görtz–Wedhorn) is not needed.

Replacement statement:

```latex
\begin{lemma}
	\label{lem:fm_cube_locally_finite_tor_dimension}
	Let $t\colon T \to S$ be a morphism of algebraic spaces and let $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ be flat morphisms of algebraic spaces.
	Consider the diagram \eqref{diag:fm_cube_pullback} obtained by base change along $t$, as in \Cref{setup:fm_cube_pullback}.
	Then each face of \eqref{diag:fm_cube_pullback} is a tor-independent square.
\end{lemma}
```

Replacement proof:

```latex
\begin{proof}
	Each face of \eqref{diag:fm_cube_pullback} is a fibered square, and $f_i$, $f^\prime_i$, $g_i$, and $g^\prime_i$ are flat by base change.
	In each face, one of the two morphisms to the corner of the square is among these: $f_1$ and $f_2$ for the bottom face, $g_1$ and $g_2$ for the top face, $f_1$ and $f_2$ for the two faces containing $t$, and $f^\prime_2$, respectively $f^\prime_1$, for the face containing $t_1$, respectively $t_2$.
	Hence, it suffices to show that a fibered square of algebraic spaces with a flat morphism $a\colon P \to B$ and any morphism $b\colon Q \to B$ to its corner is tor-independent.
	Let $\overline{p}$ and $\overline{q}$ be geometric points of $P$ and $Q$ with the same image $\overline{s}$ in $B$.
	As $a$ is flat, $\mathcal{O}_{P,\overline{p}}$ is a flat $\mathcal{O}_{B,\overline{s}}$-module, and so
	\begin{displaymath}
		\operatorname{Tor}_i^{\mathcal{O}_{B,\overline{s}}}(\mathcal{O}_{P,\overline{p}}, \mathcal{O}_{Q,\overline{q}}) = 0 \quad \textrm{for all } i>0.
	\end{displaymath}
	That is, $P$ and $Q$ are tor-independent over $B$ \cite[\href{https://stacks.math.columbia.edu/tag/08IP}{Tag 08IP}]{StacksProject}.
\end{proof}
```

### Lem 6.11 (`lem:fm_cube_flat_base_change_natural_isomorphism`) — Hypotheses can be weakened

What the proof uses is: $f_1^\prime$ flat, quasi-compact and quasi-separated. These follow from Setup 2.20, so the statement can be given in that generality.

Replacement statement:

```latex
\begin{lemma}
	\label{lem:fm_cube_flat_base_change_natural_isomorphism}
	Let $t\colon T \to S$, $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ be morphisms of algebraic spaces, and consider the commutative diagram \eqref{diag:fm_cube_pullback} obtained by base change along $t$.
	Suppose $f^\prime_1$ is flat, quasi-compact and quasi-separated.
	Let $K\in D_{\operatorname{qc}}(Y_1 \times_{S} Y_2)$.
	Then on $D_{\operatorname{qc}}$ there is a natural isomorphism
	\begin{displaymath}
		\alpha^K\colon \mathbf{L} t_2^\ast \circ \Phi_{K} \to \Phi_{\mathbf{L}(t^\prime)^\ast K} \circ \mathbf{L} t_1^\ast.
	\end{displaymath}
\end{lemma}
```

### Lem 6.12 (`lem:pushforward_coherent_support_is_image`) — Hypotheses can be weakened; alternative proof

* "Flat" can be dropped: $f$ proper and $X$ Noetherian suffice.
* Shorter proof without Lemma 2.9 or flat base change: $f(Z)$ is closed since $f$ is universally closed, $E$ is supported on $|f|^{-1}(f(Z))$, and $\mathbf{R}f_\ast$ sends objects supported on $|f|^{-1}(T)$ to objects supported on $T$ for $T$ closed (Stacks 0AFJ).

Replacement statement:

```latex
\begin{lemma}
	\label{lem:pushforward_coherent_support_is_image}
	Let $f\colon Y \to X$ be a proper morphism of Noetherian algebraic spaces. Choose a closed subset $Z\subseteq |Y|$. Then $\mathbf{R}f_\ast D^b_{\operatorname{coh},Z}(Y) \subseteq D^b_{\operatorname{coh},f(Z)}(X)$.
\end{lemma}
```

Replacement proof:

```latex
\begin{proof}
	Let $E\in D^b_{\operatorname{coh},Z}(Y)$.
	As $f$ is proper, $\mathbf{R}f_\ast E\in D^b_{\operatorname{coh}}(X)$ \cite[\href{https://stacks.math.columbia.edu/tag/08GK}{Tag 08GK}]{StacksProject}.
	Since $f$ is proper, it is universally closed, and so $f(Z)\subseteq |X|$ is closed.
	Moreover, $\operatorname{Supp}(E)\subseteq Z\subseteq |f|^{-1}(f(Z))$; that is, every cohomology sheaf of $E$ is supported on $|f|^{-1}(f(Z))$.
	Hence, every cohomology sheaf of $\mathbf{R}f_\ast E$ is supported on $f(Z)$ \cite[\href{https://stacks.math.columbia.edu/tag/0AFJ}{Tag 0AFJ}]{StacksProject}.
	Therefore, $\operatorname{Supp}(\mathbf{R}f_\ast E)\subseteq f(Z)$, and so $\mathbf{R}f_\ast E \in D^b_{\operatorname{coh},f(Z)}(X)$.
\end{proof}
```

### Lem 6.13 (`lem:reflecting_bounded_pseudocoherence_perfectness_trivial_case`) — Hypotheses can be weakened; alternative proof

* Only $p\notin(f_1\circ f_2^\prime)(\operatorname{Supp}(K))$ is needed: none of Setup 2.20 nor $K\in D^b_{\operatorname{coh}}$, and the vanishing $\Phi_{\mathbf{L}(t^\prime)^\ast K}(E)\cong0$ holds for every $E\in D(\mathcal{O})$.
* The vanishing is Stacks 08GF and 04K5 directly; Lemmas 2.9 and 2.8 are not needed.

Replacement statement:

```latex
\begin{lemma}
	\label{lem:reflecting_bounded_pseudocoherence_perfectness_trivial_case}
	Let $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ be morphisms of algebraic spaces.
	Let $K\in D_{\operatorname{qc}}(Y_1 \times_{S} Y_2)$.
	For any $p\not \in (f_1 \circ f^\prime_2)(\operatorname{Supp}(K))$, and for any representative $t\colon \operatorname{Spec}(k) \to S$ of $p$, with the commutative diagram \eqref{diag:fm_cube_pullback} obtained by base change along $t$, one has that $\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over $Y_1 \times_{S} \operatorname{Spec}(k)$ (resp.\ $Y_2 \times_{S} \operatorname{Spec}(k)$).
	Moreover, $\Phi_{\mathbf{L}(t^\prime)^\ast K}(E)\cong 0$ for all $E\in D(Y_1\times_S \operatorname{Spec}(k))$.
\end{lemma}
```

Replacement proof:

```latex
\begin{proof}
	We claim that $\mathbf{L}(t^\prime)^\ast K\cong 0$ for all such $p$ and all representatives $t$ of $p$.
	Every point of $\operatorname{Spec}(k)$ is sent by $|t|$ to $p$, because $t$ composed with any morphism from the spectrum of a field to $\operatorname{Spec}(k)$ again represents $p$ \cite[\href{https://stacks.math.columbia.edu/tag/03BT}{Tag 03BT}]{StacksProject}.
	Since $f_1 \circ f^\prime_2 \circ t^\prime = t\circ g_1 \circ g^\prime_2$, it follows that
	\begin{displaymath}
		|f_1 \circ f^\prime_2| (|t^\prime| (q)) = p \quad \textrm{for all } q\in |Y_1 \times_S Y_2 \times_S \operatorname{Spec}(k)|.
	\end{displaymath}
	As $p\not\in (f_1 \circ f^\prime_2)(\operatorname{Supp}(K))$, the image of $|t^\prime|$ is disjoint from $\operatorname{Supp}(K)$.
	The cohomology sheaves of $K$ are supported on $\operatorname{Supp}(K)$, so the derived pullback of $K$ along a morphism whose image is disjoint from $\operatorname{Supp}(K)$ vanishes \cite[\href{https://stacks.math.columbia.edu/tag/08GF}{Tags 08GF} and \href{https://stacks.math.columbia.edu/tag/04K5}{04K5}]{StacksProject}.
	Therefore, $\mathbf{L}(t^\prime)^\ast K\cong 0$ for all $p\not\in (f_1 \circ f^\prime_2)(\operatorname{Supp}(K))$.
	In fact, the last claim becomes clear.
\end{proof}
```

### Lem 6.14 (`lem:induced_dbcoh_perf_preservation_upon_pullback_with_t_affine`) — Alternative proof

Corollary 1.4 and a classical generator of $\operatorname{Perf}(Y_1\times_S Y_2)$ can be avoided: $\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over $Y_i\times_S T$ by Proposition 4.5 for the Tor-independent face of the cube (Stacks 08IR in place of flatness); then Proposition 6.8 (1) $\Rightarrow$ (2) over $Y_1$, resp. Lemma 5.7 and Proposition 5.6 (1) $\Rightarrow$ (2) over $Y_2$.

Replacement proof:

```latex
\begin{proof}
	By base change, we know that $t_1,t_2,t^\prime$ are quasi-affine morphisms, and each algebraic space in \eqref{diag:fm_cube_pullback} is Noetherian (see \Cref{rmk:fm_cube_pullback}).
	By base change, $g_1,g_2, f^\prime_2,f^\prime_1,g_2^\prime,g_1^\prime$ are proper flat morphisms.
	By \Cref{lem:pseudocoherence_affine_faithfully_flat_cover}, $\mathbf{L}(t^\prime)^\ast K$ is pseudocoherent.

	Suppose $K$ is relatively perfect over $Y_2$, i.e.\ $K$ is $f^\prime_1$-perfect.
	Consider the fibered square
	\begin{displaymath}
		\begin{tikzcd}
			{Y_1\times_{S} Y_2\times_{S} T} & {Y_2\times_{S} T} \\
			{Y_1\times_{S} Y_2} & {Y_2.}
			\arrow["{g_1^\prime}", from=1-1, to=1-2]
			\arrow["{t^\prime}"', from=1-1, to=2-1]
			\arrow["{t_2}", from=1-2, to=2-2]
			\arrow["{f^\prime_1}"', from=2-1, to=2-2]
		\end{tikzcd}
	\end{displaymath}
	It is a face of \eqref{diag:fm_cube_pullback}, hence tor-independent by \Cref{lem:fm_cube_locally_finite_tor_dimension}.
	The proof of \Cref{prop:relative_perfect_smooth_locality_ascent} uses the flatness of $s$ only through the base change isomorphism $\mathbf{L}f^\ast \mathbf{R}s_\ast \cong \mathbf{R}s^\prime_\ast \mathbf{L}(f^\prime)^\ast$, which holds for every tor-independent fibered square \cite[\href{https://stacks.math.columbia.edu/tag/08IR}{Tag 08IR}]{StacksProject}.
	Applying it to the square above with $s = t_2$, which is quasi-affine, shows that $\mathbf{L}(t^\prime)^\ast K$ is $g^\prime_1$-perfect, i.e.\ relatively perfect over $Y_2\times_S T$.
	As $g^\prime_1$ is a proper morphism of Noetherian algebraic spaces and $\mathbf{L}(t^\prime)^\ast K$ is pseudocoherent, \Cref{lem:f_perf_implies_perf_preserved} shows that $\mathbf{L}(t^\prime)^\ast K$ is $g^\prime_1$-quasi-perfect.
	Thus, \Cref{prop:preservation_of_perfect}, applied to $g_1$ and $g_2$, says $\Phi_{\mathbf{L}(t^\prime)^\ast K}$ restricts to an exact functor on $\operatorname{Perf}$.

	Suppose $K$ is relatively perfect over $Y_1$, i.e.\ $K$ is $f^\prime_2$-perfect.
	The same argument, applied to the face
	\begin{displaymath}
		\begin{tikzcd}
			{Y_1\times_{S} Y_2\times_{S} T} & {Y_1\times_{S} T} \\
			{Y_1\times_{S} Y_2} & {Y_1}
			\arrow["{g_2^\prime}", from=1-1, to=1-2]
			\arrow["{t^\prime}"', from=1-1, to=2-1]
			\arrow["{t_1}", from=1-2, to=2-2]
			\arrow["{f^\prime_2}"', from=2-1, to=2-2]
		\end{tikzcd}
	\end{displaymath}
	with $s = t_1$, shows that $\mathbf{L}(t^\prime)^\ast K$ is $g^\prime_2$-perfect, i.e.\ relatively perfect over $Y_1\times_S T$.
	Since $T$ is Noetherian, $g_1$ and $g_2$ are proper, and $\mathbf{L}(t^\prime)^\ast K$ is pseudocoherent, \Cref{prop:preservation_of_dbcoh} says $\Phi_{\mathbf{L}(t^\prime)^\ast K}$ restricts to an exact functor on $D^b_{\operatorname{coh}}$.
\end{proof}
```

### Prop 6.15 (`prop:reflecting_bounded_pseudocoherence_perfectness`) — Hypotheses can be weakened; alternative proof

* Part (1) uses none of Setup 2.20 and only $K\in D_{\operatorname{qc}}(Y_1\times_S Y_2)$. Parts (2), (3) over $Y_1$ use only $f_1$ proper and $f_2$ proper and flat (symmetrically over $Y_2$).
* Part (1) is Proposition 4.6 for the cartesian face of the cube over $Y_i$, with Lemma 2.15; Corollary 1.4 and Lemma 6.11 are not needed.
* In (2), (3): form $M=\mathbf{R}(f_2^\prime)_\ast(K\otimes^{\mathbf{L}}P)$ for every perfect $P$ (no compact generator, no Lemma 6.12); in (3) take a common extension of the given representative of $f_1(p)$ with $f_1\circ h_1$ as representative of $p$, so Lemma 6.14 and part (1) are not used; finish with Proposition 6.2 "$\Leftarrow$" in place of Corollary 1.4.

Replacement statement:

```latex
\begin{proposition}
	\label[proposition]{prop:reflecting_bounded_pseudocoherence_perfectness}
	Let $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ be morphisms of algebraic spaces.
	For a morphism $t\colon T \to S$ of algebraic spaces, consider the commutative diagram \eqref{diag:fm_cube_pullback} obtained by base change along $t$.
	\begin{enumerate}[label=(\arabic*), ref=\theremark(\arabic*)]
		\item \label[proposition]{prop:reflecting_bounded_pseudocoherence_perfectness1} Let $K\in D_{\operatorname{qc}}(Y_1 \times_{S} Y_2)$. If $\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over $Y_1 \times_{S} T$ (resp.\ $Y_2 \times_{S} T$) where $t$ is faithfully flat, then $K$ is relatively perfect over $Y_1$ (resp.\ $Y_2$).
		\item \label[proposition]{prop:reflecting_bounded_pseudocoherence_perfectness2} Suppose $S$ is Noetherian, $f_1$ is proper and $f_2$ is proper and flat (resp.\ $f_1$ is proper and flat and $f_2$ is proper), and let $K\in D^b_{\operatorname{coh}}(Y_1 \times_{S} Y_2)$. If $\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over $Y_1 \times_{S} \operatorname{Spec}(k)$ (resp.\ $Y_2 \times_{S} \operatorname{Spec}(k)$) for all morphisms $t\colon \operatorname{Spec}(k) \to S$ from a field, then $K$ is relatively perfect over $Y_1$ (resp.\ $Y_2$).
		\item \label[proposition]{prop:reflecting_bounded_pseudocoherence_perfectness3} Suppose $S$ is Noetherian, $f_1$ is proper and $f_2$ is proper and flat (resp.\ $f_1$ is proper and flat and $f_2$ is proper), and let $K\in D^b_{\operatorname{coh}}(Y_1 \times_{S} Y_2)$. If for every closed point $p\in |S|$ there exists a representative $t\colon \operatorname{Spec}(k) \to S$ of $p$ such that $\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over $Y_1\times_{S} \operatorname{Spec}(k)$ (resp.\ $Y_2 \times_{S} \operatorname{Spec}(k)$), then $K$ is relatively perfect over $Y_1$ (resp.\ $Y_2$).
	\end{enumerate}
\end{proposition}
```

Replacement proof:

```latex
\begin{proof}
	We prove the case $\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over $Y_1\times_{S} T$.
	The other case is argued similarly.

	We check the first claim.
	Consider the fibered square
	\begin{displaymath}
		\begin{tikzcd}
			{Y_1\times_{S} Y_2\times_{S} T} & {Y_1\times_{S} T} \\
			{Y_1\times_{S} Y_2} & {Y_1.}
			\arrow["{g_2^\prime}", from=1-1, to=1-2]
			\arrow["{t^\prime}"', from=1-1, to=2-1]
			\arrow["{t_1}", from=1-2, to=2-2]
			\arrow["{f^\prime_2}"', from=2-1, to=2-2]
		\end{tikzcd}
	\end{displaymath}
	Since $t$ is faithfully flat, so is its base change $t_1$.
	By hypothesis, $\mathbf{L}(t^\prime)^\ast K$ is $g^\prime_2$-perfect.
	Hence, \Cref{prop:relative_perfect_smooth_locality_descent} (whose proof uses that $\mathbf{L}(t^\prime)^\ast$ reflects boundedness on $D_{\operatorname{qc}}$, see \Cref{lem:zero_object_via_covers}) shows $K$ is $f^\prime_2$-perfect, i.e.\ $K$ is relatively perfect over $Y_1$.

	Next, we check the third claim.
	Assume for every closed point $p\in |S|$ there exists a representative $t\colon \operatorname{Spec}(k) \to S$ of $p$ such that $\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over $Y_1\times_{S} \operatorname{Spec}(k)$.
	Let $P\in \operatorname{Perf}(Y_1\times_S Y_2)$.
	Since $K\otimes^{\mathbf{L}} P$ is a bounded pseudocoherent complex and $f^\prime_2$ is proper,
	\begin{displaymath}
		M := \mathbf{R}(f^\prime_2)_\ast (K\otimes^{\mathbf{L}} P) \in D^b_{\operatorname{coh}}(Y_1).
	\end{displaymath}
	We show that $M$ is perfect.
	By \Cref{prop:perfectness} (specifically, $\eqref{prop:perfectness4_some_closed} \implies \eqref{prop:perfectness1}$), it suffices to show that every closed point of $|Y_1|$ has a representative $y\colon \operatorname{Spec}(\ell) \to Y_1$ such that $\mathbf{L}y^\ast M\in D^b_{\operatorname{qc}}(\operatorname{Spec}(\ell))$.
	Choose a closed point $p\in |Y_1|$.
	Since $f_1$ is closed, $f_1 (p) \in |S|$ is closed.
	By the hypotheses, there exists a representative $t\colon \operatorname{Spec}(k) \to S$ of $f_1 (p)$ such that $\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over $Y_1\times_{S} \operatorname{Spec}(k)$.
	Let $h_1\colon \operatorname{Spec}(k_0) \to Y_1$ be a representative of $p$.
	Then $f_1\circ h_1$ and $t$ both represent $f_1(p)$, so there exist a field $\ell$ and a commutative diagram
	\begin{displaymath}
		\begin{tikzcd}
			{\operatorname{Spec}(\ell)} & {\operatorname{Spec}(k)} \\
			{\operatorname{Spec}(k_0)} & {S}
			\arrow["a", from=1-1, to=1-2]
			\arrow["b"', from=1-1, to=2-1]
			\arrow["t", from=1-2, to=2-2]
			\arrow["{f_1\circ h_1}"', from=2-1, to=2-2]
		\end{tikzcd}
	\end{displaymath}
	\cite[\href{https://stacks.math.columbia.edu/tag/03BT}{Tags 03BT} and \href{https://stacks.math.columbia.edu/tag/03BU}{03BU}]{StacksProject}.
	The composition $y := h_1\circ b\colon \operatorname{Spec}(\ell) \to Y_1$ is a representative of $p$, and $f_1\circ y = t\circ a$.
	Hence, $y$ factors as $y = t_1\circ h$ for a morphism $h\colon \operatorname{Spec}(\ell) \to Y_1\times_S \operatorname{Spec}(k)$.
	There is a fibered square
	\begin{displaymath}
		\begin{tikzcd}
			{Y_1\times_{S} Y_2\times_{S} \operatorname{Spec}(k)} & {Y_1\times_{S} \operatorname{Spec}(k)} \\
			{Y_1\times_{S} Y_2} & {Y_1}
			\arrow["{g_2^\prime}"', from=1-1, to=1-2]
			\arrow["{t^\prime}"', from=1-1, to=2-1]
			\arrow["{t_1}", from=1-2, to=2-2]
			\arrow["{f^\prime_2}"', from=2-1, to=2-2]
		\end{tikzcd}
	\end{displaymath}
	in which $g^\prime_2$ is a proper morphism of Noetherian algebraic spaces.
	The complex $\mathbf{L}(t^\prime)^\ast K$ is pseudocoherent and $g^\prime_2$-perfect, so it is $g^\prime_2$-quasi-perfect by \Cref{lem:f_perf_implies_perf_preserved}.
	By flat base change,
	\begin{displaymath}
		\begin{aligned}
			\mathbf{L}t_1^\ast M
			&\cong \mathbf{R}(g^\prime_2)_\ast \mathbf{L}(t^\prime)^\ast ( K \otimes^{\mathbf{L}} P)
			\\&\cong \mathbf{R}(g^\prime_2)_\ast (\mathbf{L}(t^\prime)^\ast K \otimes^{\mathbf{L}} \mathbf{L}(t^\prime)^\ast P)
			\\&\in \operatorname{Perf}(Y_1\times_{S} \operatorname{Spec}(k)),
		\end{aligned}
	\end{displaymath}
	because $\mathbf{L}(t^\prime)^\ast P$ is perfect.
	This implies that
	\begin{displaymath}
		\mathbf{L}y^\ast M
		\cong \mathbf{L}h^\ast \mathbf{L}t_1^\ast M
		\in D^b_{\operatorname{coh}}(\ell),
	\end{displaymath}
	because the derived pullback of perfect complexes remains perfect.
	Thus, $M$ is perfect.
	As $P$ was arbitrary, $K$ is $f^\prime_2$-quasi-perfect.
	Since $K\in D^b_{\operatorname{coh}}(Y_1\times_S Y_2)$ and $f^\prime_2$ is a proper morphism of Noetherian algebraic spaces, \Cref{prop:stacky_all_coincide} shows $K$ is $f^\prime_2$-perfect, i.e.\ $K$ is relatively perfect over $Y_1$.

	Lastly, the second claim is a special case of the third, as every closed point of $|S|$ has a representative.
\end{proof}
```

### Thm 6.16 (`thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine`) — Hypotheses can be weakened; alternative proof

* Over $Y_1$ only $f_1$ proper and $f_2$ proper and flat are used (symmetrically over $Y_2$).
* (1) $\Rightarrow$ (2) is Proposition 4.5 for the Tor-independent face of the cube, in place of Lemma 6.14 with Corollary 1.4; (1) $\Rightarrow$ (6) is the case $t=1_S$.

Replacement statement:

```latex
\begin{theorem}
	\label[theorem]{thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine}
	Let $S$ be a Noetherian algebraic space, and let $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ be proper morphisms of algebraic spaces with $f_2$ (resp.\ $f_1$) flat.
	For a morphism $t\colon T \to S$ of algebraic spaces, consider the commutative diagram \eqref{diag:fm_cube_pullback} obtained by base change along $t$.
	Let $K\in D^b_{\operatorname{coh}}(Y_1 \times_{S} Y_2)$.
	Then the following are equivalent:
	\begin{enumerate}
		\item \label[theorem]{thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine1} $K$ is relatively perfect over $Y_1$ (resp.\ $Y_2$)
		\item \label[theorem]{thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine2} $\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over $Y_1\times_{S} T$ (resp.\ $Y_2 \times_{S} T$) for every quasi-affine morphism $t$ from a Noetherian algebraic space
		\item \label[theorem]{thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine3} $\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over $Y_1\times_{S} \operatorname{Spec}(k)$ (resp.\ $Y_2\times_{S} \operatorname{Spec}(k)$) for all morphisms $t\colon \operatorname{Spec}(k) \to S$ from a field
		\item \label[theorem]{thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine3_closed} For each closed point $p\in |S|$, $\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over $Y_1\times_{S} \operatorname{Spec}(k)$ (resp.\ $Y_2\times_{S} \operatorname{Spec}(k)$) for all morphisms $t\colon \operatorname{Spec}(k) \to S$ representing $p$
		\item \label[theorem]{thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine3_closed_some}
		For each closed point $p\in |S|$, $\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over $Y_1\times_{S} \operatorname{Spec}(k)$ (resp.\ $Y_2\times_{S} \operatorname{Spec}(k)$) for some morphism $t\colon \operatorname{Spec}(k) \to S$ representing $p$
		\item \label[theorem]{thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine4} $\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over $Y_1\times_{S} T$ (resp.\ $Y_2\times_{S} T$) for some faithfully flat morphism $t\colon T \to S$ of Noetherian algebraic spaces.
	\end{enumerate}
\end{theorem}
```

Replacement proof:

```latex
\begin{proof}
	We only prove the case of being relatively perfect over $Y_1$, since the other follows analogously.

	First, \eqref{thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine1} implies \eqref{thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine2}.
	Let $t\colon T \to S$ be a quasi-affine morphism from a Noetherian algebraic space.
	By base change, $t_1$ is quasi-affine, and each algebraic space in \eqref{diag:fm_cube_pullback} is Noetherian (see \Cref{rmk:fm_cube_pullback}).
	Consider the fibered square
	\begin{displaymath}
		\begin{tikzcd}
			{Y_1\times_{S} Y_2\times_{S} T} & {Y_1\times_{S} T} \\
			{Y_1\times_{S} Y_2} & {Y_1.}
			\arrow["{g_2^\prime}", from=1-1, to=1-2]
			\arrow["{t^\prime}"', from=1-1, to=2-1]
			\arrow["{t_1}", from=1-2, to=2-2]
			\arrow["{f^\prime_2}"', from=2-1, to=2-2]
		\end{tikzcd}
	\end{displaymath}
	It is a face of \eqref{diag:fm_cube_pullback}, hence tor-independent by \Cref{lem:fm_cube_locally_finite_tor_dimension}.
	The proof of \Cref{prop:relative_perfect_smooth_locality_ascent} uses the flatness of $s$ only through the base change isomorphism $\mathbf{L}f^\ast \mathbf{R}s_\ast \cong \mathbf{R}s^\prime_\ast \mathbf{L}(f^\prime)^\ast$, which holds for every tor-independent fibered square \cite[\href{https://stacks.math.columbia.edu/tag/08IR}{Tag 08IR}]{StacksProject}.
	Applying it to the square above with $s = t_1$, the $f^\prime_2$-perfect complex $K$ has $g^\prime_2$-perfect derived pullback $\mathbf{L}(t^\prime)^\ast K$; that is, $\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over $Y_1\times_S T$.
	Moreover, \eqref{thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine2} implies \eqref{thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine3} because $S$ is quasi-separated \cite[\href{https://stacks.math.columbia.edu/tag/09TF}{Tag 09TF}]{StacksProject}.
	Clearly, \eqref{thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine3} $\implies$
	\eqref{thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine3_closed} $\implies$
	\eqref{thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine3_closed_some}.
	By \Cref{prop:reflecting_bounded_pseudocoherence_perfectness3}, \eqref{thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine3_closed_some} implies \eqref{thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine1}.

	Furthermore, \eqref{thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine1} implies \eqref{thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine4}: take $t = 1_{S}$, which is quasi-affine and faithfully flat, and apply \eqref{thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine1} $\implies$ \eqref{thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine2}.
	Lastly, by \Cref{prop:reflecting_bounded_pseudocoherence_perfectness1}, \eqref{thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine4} implies \eqref{thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine1}.
\end{proof}
```

### Cor 6.18 (`cor:noetherian_base_change_for_relative_perfectness`) — Hypotheses can be weakened; alternative proof

* No hypothesis on $K$ is needed (the paper has $K\in D^b_{\operatorname{coh}}$), and $f_1$ need not be flat (symmetrically over $Y_2$).
* After the quasi-affine case for $t\circ s$, apply Proposition 4.6 to the cartesian square between the cubes of $t\circ s$ and of $t$, whose lower arrow is flat and surjective; Theorem 6.16 (6) $\Rightarrow$ (1) is not needed. No LaTeX prepared.

### Lem 7.12 (`lem:pseudofunctoriality_isos_are_conjugate`) — Hypotheses can be weakened

The square can be any commutative square of algebraic spaces and the functors can be taken on $D(\mathcal{O})$; qcqs and $D_{\operatorname{qc}}$ are not needed. No LaTeX prepared. (Relevant if you revise Section 7.)

### Lem 7.17 (`lem:base_change_mates_pasting`) — Hypotheses can be weakened; alternative proof

* Same generality as Lemma 7.12: any commutative squares, functors on $D(\mathcal{O})$.
* Item (1) can be proved from description (2) of Lemma-Definition 7.13 ($\theta_\square$ as the right mate of $\lambda_\square$) by vertical pasting of mates; the paper uses description (1). (Relevant if you revise Section 7.)

Replacement proof:

```latex
\begin{proof}
	The proof of \ref{lem:lower_star_upper_cross_pastes_horizontally}
	will leverage \ref{lem:upper_star_lower_star_pastes_horizontally}.
	Throughout the proof, we will write several mate diagrams.
	When doing so, in such diagrams we will follow the following conventions (see e.g.\ \eqref{eq:pseudofunct_of_lower_star_and_upper_star_upper_cross_vert_paste}):
	\begin{itemize}
		\item Every functor is assumed to be derived.
		\item We will simply write $Z$ instead of $D_{\operatorname{qc}}(Z)$, for $Z\in\{X,X^\prime,Y^\prime,Y^{\prime\prime}\}$.
	\end{itemize}

	Let us show \ref{lem:upper_star_lower_star_pastes_horizontally}.
	By \Cref{def:right_upper_star_lower_star_bc} of this base change morphism, we have the following mate diagrams:
	\begin{equation}
		\label{eq:pseudofunct_of_lower_star_and_upper_star_upper_cross_vert_paste}
		\begin{tikzcd}[column sep=large]
			Y & {Y^\prime} & {Y^{\prime\prime}} && Y & {Y^\prime} & {Y^{\prime\prime}} \\
			X & {X^\prime} & {X^{\prime\prime}} && X & {X^\prime} & {X^{\prime\prime}}
			\arrow["{h^\ast}", from=1-1, to=1-2]
			\arrow["{f^\ast}"', from=1-1, to=2-1]
			\arrow["{(h^\prime)^\ast}", from=1-2, to=1-3]
			\arrow["{\lambda_r}"',  shorten <=2pt, shorten >=2pt, Rightarrow,  from=1-2, to=2-1]
			\arrow["{(f^\prime)^\ast}"{description}, from=1-2, to=2-2]
			\arrow["{\lambda_l}"',  shorten <=2pt, shorten >=2pt, Rightarrow,  from=1-3, to=2-2]
			\arrow[""{name=0, anchor=center, inner sep=0}, "{(f^{\prime\prime})^\ast}", from=1-3, to=2-3]
			\arrow["{h^\ast}", from=1-5, to=1-6]
			\arrow["{\vartheta_r}",  shorten <=2pt, shorten >=2pt, Rightarrow,  from=1-5, to=2-6]
			\arrow["{(h^\prime)^\ast}", from=1-6, to=1-7]
			\arrow["{\vartheta_l}",  shorten <=2pt, shorten >=2pt, Rightarrow,  from=1-6, to=2-7]
			\arrow["{g^\ast}"', from=2-1, to=2-2]
			\arrow["{(g^\prime)^\ast}"', from=2-2, to=2-3]
			\arrow[""{name=1, anchor=center, inner sep=0}, "{f_\ast}", from=2-5, to=1-5]
			\arrow["{g^\ast}"', from=2-5, to=2-6]
			\arrow["{f^\prime_\ast}"{description}, from=2-6, to=1-6]
			\arrow["{(g^\prime)^\ast}"', from=2-6, to=2-7]
			\arrow["{f^{\prime\prime}_\ast}"', from=2-7, to=1-7]
			\arrow["\leftrightsquigarrow"{description}, draw=none, from=0, to=1]
		\end{tikzcd}
	\end{equation}
	Here, in the left mate, $\lambda_r\colon \mathbf{L}(f^\prime)^\ast\mathbf{L}h^\ast \xrightarrow{\cong} \mathbf{L}g^\ast\mathbf{L}f^\ast$ and $\lambda_l\colon \mathbf{L}(f^{\prime\prime})^\ast\mathbf{L}(h^\prime)^\ast \xrightarrow{\cong} \mathbf{L}(g^\prime)^\ast\mathbf{L}(f^\prime)^\ast$ are the $\mathbf{L}(-)^\ast$-pseudofunctoriality isomorphisms of the right and left squares of \eqref{eq:horizontal_cart_rect}.
	The resulting pasted right mate in \eqref{eq:pseudofunct_of_lower_star_and_upper_star_upper_cross_vert_paste} is \eqref{eq:upper_star_lower_star_hor_paste}.
	The pseudofunctoriality isomorphisms $\mathbf{L}(h\circ h^\prime)^\ast \cong \mathbf{L}(h^\prime)^\ast\mathbf{L}h^\ast$ and $\mathbf{L}(g\circ g^\prime)^\ast \cong \mathbf{L}(g^\prime)^\ast\mathbf{L}g^\ast$ are squares whose vertical adjunctions are identities, and such a square is its own mate.
	Hence, by \Cref{lem:mates_double_cat_iso}, it suffices to show that, under these identifications, the pasted left mate in \eqref{eq:pseudofunct_of_lower_star_and_upper_star_upper_cross_vert_paste},
	\begin{displaymath}
		\mathbf{L}(f^{\prime\prime})^\ast\mathbf{L}(h^\prime)^\ast\mathbf{L}h^\ast
		\xrightarrow{\lambda_l\mathbf{L}h^\ast}
		\mathbf{L}(g^\prime)^\ast\mathbf{L}(f^\prime)^\ast\mathbf{L}h^\ast
		\xrightarrow{\mathbf{L}(g^\prime)^\ast\lambda_r}
		\mathbf{L}(g^\prime)^\ast\mathbf{L}g^\ast\mathbf{L}f^\ast
	\end{displaymath}
	identifies with the pseudofunctoriality isomorphism $\mathbf{L}(f^{\prime\prime})^\ast\mathbf{L}(h\circ h^\prime)^\ast\cong\mathbf{L}(g\circ g^\prime)^\ast\mathbf{L}f^\ast$ of the outer rectangle of \eqref{eq:horizontal_cart_rect}.
	This follows from the fact that $\mathbf{L}(-)^\ast$ is a pseudofunctor (this is one of the numerous claims contained in \Cref{lem:spacey_Lipman_Hashimoto}), so in particular,
	the pseudofunctoriality isomorphism is associative, i.e.\ \cite[(3.6.5.2)]{Lipman:2009} holds for $\mathbf{L}(-)^\ast$; it is applied three times, to the triple composites $h\circ h^\prime\circ f^{\prime\prime}$, $h\circ f^\prime\circ g^\prime$ and $f\circ g\circ g^\prime$.
	This finishes the proof of the claim for $^\ast$-$_\ast$ base change morphism.

	We next show \ref{lem:lower_star_upper_cross_pastes_horizontally}.
	This is the claim made at the end in the proof of \cite[\href{https://stacks.math.columbia.edu/tag/0E5F}{Tag 0E5F}]{StacksProject},
	where it is said that the argument is `dual' to \ref{lem:upper_star_lower_star_pastes_horizontally}.
	We develop this idea.
	Consider the following diagram of natural transformations:
	\begin{equation}
		\label{eq:upper_star_lower_star_left_mates}
		% https://q.uiver.app/#q=WzAsMTIsWzAsMCwiWCJdLFsxLDAsIlgiXSxbMiwwLCJYIl0sWzMsMCwiWCJdLFswLDIsIllee1xccHJpbWVcXHByaW1lfSJdLFsxLDIsIllee1xccHJpbWVcXHByaW1lfSJdLFsyLDIsIllee1xccHJpbWVcXHByaW1lfSJdLFszLDIsIllee1xccHJpbWVcXHByaW1lfSJdLFswLDEsIlheXFxwcmltZSJdLFsxLDEsIlheXFxwcmltZSJdLFsyLDEsIlleXFxwcmltZSJdLFszLDEsIlleXFxwcmltZSJdLFs5LDEwLCJmX1xcYXN0XlxccHJpbWUiLDFdLFswLDEsIiIsMix7ImxldmVsIjoyLCJzdHlsZSI6eyJoZWFkIjp7Im5hbWUiOiJub25lIn19fV0sWzEsMiwiIiwyLHsibGV2ZWwiOjIsInN0eWxlIjp7ImhlYWQiOnsibmFtZSI6Im5vbmUifX19XSxbMiwzLCIiLDIseyJsZXZlbCI6Miwic3R5bGUiOnsiaGVhZCI6eyJuYW1lIjoibm9uZSJ9fX1dLFs4LDksIiIsMix7ImxldmVsIjoyLCJzdHlsZSI6eyJoZWFkIjp7Im5hbWUiOiJub25lIn19fV0sWzEwLDExLCIiLDIseyJsZXZlbCI6Miwic3R5bGUiOnsiaGVhZCI6eyJuYW1lIjoibm9uZSJ9fX1dLFs0LDUsIiIsMix7ImxldmVsIjoyLCJzdHlsZSI6eyJoZWFkIjp7Im5hbWUiOiJub25lIn19fV0sWzUsNiwiIiwyLHsibGV2ZWwiOjIsInN0eWxlIjp7ImhlYWQiOnsibmFtZSI6Im5vbmUifX19XSxbNiw3LCIiLDIseyJsZXZlbCI6Miwic3R5bGUiOnsiaGVhZCI6eyJuYW1lIjoibm9uZSJ9fX1dLFswLDgsImdeXFxhc3QiLDJdLFsxLDksImdeXFxhc3QiLDFdLFsyLDEwLCJmX1xcYXN0XlxccHJpbWUgZ15cXGFzdCIsMV0sWzMsMTEsImheXFxhc3QgZl9cXGFzdCJdLFsxMSw3LCJoXntcXHByaW1lXFxhc3R9Il0sWzEwLDYsImhee1xccHJpbWVcXGFzdH0iLDFdLFs5LDUsImhee1xccHJpbWUqfWZfKl5cXHByaW1lIiwxXSxbOCw0LCJmX1xcYXN0XntcXHByaW1lXFxwcmltZX1nXlxccHJpbWVfXFxhc3QiLDJdLFsxLDgsIiIsMSx7InNob3J0ZW4iOnsic291cmNlIjoyMCwidGFyZ2V0IjoyMH0sImxldmVsIjoyLCJzdHlsZSI6eyJoZWFkIjp7Im5hbWUiOiJub25lIn19fV0sWzksNCwiXFx2YXJ0aGV0YV9sIiwyLHsic2hvcnRlbiI6eyJzb3VyY2UiOjIwLCJ0YXJnZXQiOjIwfSwibGV2ZWwiOjJ9XSxbMTAsNSwiIiwyLHsic2hvcnRlbiI6eyJzb3VyY2UiOjIwLCJ0YXJnZXQiOjIwfSwibGV2ZWwiOjIsInN0eWxlIjp7ImhlYWQiOnsibmFtZSI6Im5vbmUifX19XSxbMTEsNiwiIiwxLHsic2hvcnRlbiI6eyJzb3VyY2UiOjIwLCJ0YXJnZXQiOjIwfSwibGV2ZWwiOjIsInN0eWxlIjp7ImhlYWQiOnsibmFtZSI6Im5vbmUifX19XSxbMywxMCwiXFx2YXJ0aGV0YV9yIiwyLHsic2hvcnRlbiI6eyJzb3VyY2UiOjIwLCJ0YXJnZXQiOjIwfSwibGV2ZWwiOjJ9XSxbMiw5LCIiLDIseyJzaG9ydGVuIjp7InNvdXJjZSI6MjAsInRhcmdldCI6MjB9LCJsZXZlbCI6Miwic3R5bGUiOnsiaGVhZCI6eyJuYW1lIjoibm9uZSJ9fX1dXQ==
		\begin{tikzcd}[sep=large]
			X & X & X & X \\
			{X^\prime} & {X^\prime} & {Y^\prime} & {Y^\prime} \\
			{Y^{\prime\prime}} & {Y^{\prime\prime}} & {Y^{\prime\prime}} & {Y^{\prime\prime}.}
			\arrow[equals,  from=1-1, to=1-2]
			\arrow["{g^\ast}"', from=1-1, to=2-1]
			\arrow[equals,  from=1-2, to=1-3]
			\arrow[ equals,  from=1-2, to=2-1]
			\arrow["{g^\ast}"{description}, from=1-2, to=2-2]
			\arrow[equals,  from=1-3, to=1-4]
			\arrow[ equals,  from=1-3, to=2-2]
			\arrow["{f_\ast^\prime g^\ast}"{description}, from=1-3, to=2-3]
			\arrow["{\vartheta_r}"',  shorten <=2pt, shorten >=2pt, Rightarrow,  from=1-4, to=2-3]
			\arrow["{h^\ast f_\ast}", from=1-4, to=2-4]
			\arrow[equals,  from=2-1, to=2-2]
			\arrow["{f_\ast^{\prime\prime}g^\prime_\ast}"', from=2-1, to=3-1]
			\arrow["{f_\ast^\prime}"{description}, from=2-2, to=2-3]
			\arrow["{\vartheta_l}"',  shorten <=2pt, shorten >=2pt, Rightarrow,  from=2-2, to=3-1]
			\arrow["{h^{\prime \ast}f_\ast^\prime}"{description}, from=2-2, to=3-2]
			\arrow[equals,  from=2-3, to=2-4]
			\arrow[ equals,  from=2-3, to=3-2]
			\arrow["{(h^\prime)^\ast}"{description}, from=2-3, to=3-3]
			\arrow[ equals,  from=2-4, to=3-3]
			\arrow["{(h^\prime)^\ast}", from=2-4, to=3-4]
			\arrow[equals,  from=3-1, to=3-2]
			\arrow[equals,  from=3-2, to=3-3]
			\arrow[equals,  from=3-3, to=3-4]
		\end{tikzcd}
	\end{equation}
	The resulting pasted $2$-cell equals \eqref{eq:upper_star_lower_star_hor_paste}, which we know identifies with
	\begin{displaymath}
		\vartheta_{\textrm{rect}}\colon
		\mathbf{L}(h\circ h^\prime)^\ast
		\mathbf{R}f_\ast
		\xrightarrow{\cong}
		\mathbf{R}f^{\prime\prime}_\ast
		\mathbf{L}(g\circ g^\prime)^\ast,
	\end{displaymath}
	the $^\ast$-$_\ast$ base change morphism for the outer rectangle in \eqref{eq:horizontal_cart_rect}.
	By definition, the right conjugate of $\vartheta_{\textrm{rect}}$ is
	\begin{displaymath}
		\xi_{\textrm{rect}}\colon
		\mathbf{R}(g\circ g^\prime)_\ast (f^{\prime\prime})^\times
		\to f^\times \mathbf{R}(h\circ h^\prime)_\ast,
	\end{displaymath}
	the $_\ast$-$^\times$ base change morphism for the outer rectangle.
	Taking mates in \eqref{eq:upper_star_lower_star_left_mates}, it follows from \Cref{lem:mates_double_cat_iso} that $\xi_{\textrm{rect}}$ identifies with the resulting pasted $2$-cell of:
	\begin{equation}
		\label{eq:lower_star_upper_cross_right_mates}
		% https://q.uiver.app/#q=WzAsMTIsWzAsMCwiWCJdLFsxLDAsIlgiXSxbMiwwLCJYIl0sWzMsMCwiWCJdLFswLDIsIllee1xccHJpbWVcXHByaW1lfSJdLFsxLDIsIllee1xccHJpbWVcXHByaW1lfSJdLFsyLDIsIllee1xccHJpbWVcXHByaW1lfSJdLFszLDIsIllee1xccHJpbWVcXHByaW1lfSJdLFswLDEsIlheXFxwcmltZSJdLFsxLDEsIlheXFxwcmltZSJdLFsyLDEsIlleXFxwcmltZSJdLFszLDEsIlleXFxwcmltZSJdLFs5LDEwLCJmX1xcYXN0XlxccHJpbWUiLDFdLFswLDEsIiIsMix7ImxldmVsIjoyLCJzdHlsZSI6eyJoZWFkIjp7Im5hbWUiOiJub25lIn19fV0sWzEsMiwiIiwyLHsibGV2ZWwiOjIsInN0eWxlIjp7ImhlYWQiOnsibmFtZSI6Im5vbmUifX19XSxbMiwzLCIiLDIseyJsZXZlbCI6Miwic3R5bGUiOnsiaGVhZCI6eyJuYW1lIjoibm9uZSJ9fX1dLFs4LDksIiIsMix7ImxldmVsIjoyLCJzdHlsZSI6eyJoZWFkIjp7Im5hbWUiOiJub25lIn19fV0sWzEwLDExLCIiLDIseyJsZXZlbCI6Miwic3R5bGUiOnsiaGVhZCI6eyJuYW1lIjoibm9uZSJ9fX1dLFs0LDUsIiIsMix7ImxldmVsIjoyLCJzdHlsZSI6eyJoZWFkIjp7Im5hbWUiOiJub25lIn19fV0sWzUsNiwiIiwyLHsibGV2ZWwiOjIsInN0eWxlIjp7ImhlYWQiOnsibmFtZSI6Im5vbmUifX19XSxbNiw3LCIiLDIseyJsZXZlbCI6Miwic3R5bGUiOnsiaGVhZCI6eyJuYW1lIjoibm9uZSJ9fX1dLFs4LDAsImdfXFxhc3QiXSxbOSwxLCJnX1xcYXN0IiwxXSxbMTAsMiwiZ19cXGFzdCBmXntcXHByaW1lXFx0aW1lc30iLDFdLFsxMSwzLCJmXlxcdGltZXMgaF9cXGFzdCIsMl0sWzcsMTEsImhfXFxhc3ReXFxwcmltZSIsMl0sWzYsMTAsImheXFxwcmltZV9cXGFzdCIsMV0sWzUsOSwiZl57XFxwcmltZVxcdGltZXN9aF8qXlxccHJpbWUiLDFdLFs0LDgsImdfXFxhc3ReXFxwcmltZSBmXntcXHByaW1lXFxwcmltZVxcdGltZXN9Il0sWzEsMTAsImdfKlxcZXRhIiwwLHsic2hvcnRlbiI6eyJzb3VyY2UiOjIwLCJ0YXJnZXQiOjIwfSwibGV2ZWwiOjJ9XSxbMCw5LCIiLDEseyJzaG9ydGVuIjp7InNvdXJjZSI6MjAsInRhcmdldCI6MjB9LCJsZXZlbCI6Miwic3R5bGUiOnsiaGVhZCI6eyJuYW1lIjoibm9uZSJ9fX1dLFsxMCw3LCIiLDEseyJzaG9ydGVuIjp7InNvdXJjZSI6MjAsInRhcmdldCI6MjB9LCJsZXZlbCI6Miwic3R5bGUiOnsiaGVhZCI6eyJuYW1lIjoibm9uZSJ9fX1dLFsyLDExLCJcXHhpX3IiLDAseyJzaG9ydGVuIjp7InNvdXJjZSI6MjAsInRhcmdldCI6MjB9LCJsZXZlbCI6Mn1dLFs4LDUsIlxceGlfbCIsMCx7InNob3J0ZW4iOnsic291cmNlIjoyMCwidGFyZ2V0IjoyMH0sImxldmVsIjoyfV0sWzksNiwiXFxlcHNpbG9uIGheXFxwcmltZV9cXGFzdCIsMCx7InNob3J0ZW4iOnsic291cmNlIjoyMCwidGFyZ2V0IjoyMH0sImxldmVsIjoyfV1d
		\begin{tikzcd}[sep=large]
			X & X & X & X \\
			{X^\prime} & {X^\prime} & {Y^\prime} & {Y^\prime} \\
			{Y^{\prime\prime}} & {Y^{\prime\prime}} & {Y^{\prime\prime}} & {Y^{\prime\prime},   }
			\arrow[equals,  from=1-1, to=1-2]
			\arrow[ equals,  from=1-1, to=2-2]
			\arrow[equals,  from=1-2, to=1-3]
			\arrow["{g_\ast \eta}",  shorten <=2pt, shorten >=2pt, Rightarrow,  from=1-2, to=2-3]
			\arrow[equals,  from=1-3, to=1-4]
			\arrow["{\xi_r}",  shorten <=2pt, shorten >=2pt, Rightarrow,  from=1-3, to=2-4]
			\arrow["{g_\ast}", from=2-1, to=1-1]
			\arrow[equals,  from=2-1, to=2-2]
			\arrow["{\xi_l}",  shorten <=2pt, shorten >=2pt, Rightarrow,  from=2-1, to=3-2]
			\arrow["{g_\ast}"{description}, from=2-2, to=1-2]
			\arrow["{f_\ast^\prime}"{description}, from=2-2, to=2-3]
			\arrow["{\epsilon h^\prime_\ast}",  shorten <=2pt, shorten >=2pt, Rightarrow,  from=2-2, to=3-3]
			\arrow["{g_\ast f^{\prime\times}}"{description}, from=2-3, to=1-3]
			\arrow[equals,  from=2-3, to=2-4]
			\arrow[ equals,  from=2-3, to=3-4]
			\arrow["{f^\times h_\ast}"', from=2-4, to=1-4]
			\arrow["{g_\ast^\prime f^{\prime\prime\times}}", from=3-1, to=2-1]
			\arrow[equals,  from=3-1, to=3-2]
			\arrow["{f^{\prime\times}h_\ast^\prime}"{description}, from=3-2, to=2-2]
			\arrow[equals,  from=3-2, to=3-3]
			\arrow["{h^\prime_\ast}"{description}, from=3-3, to=2-3]
			\arrow[equals,  from=3-3, to=3-4]
			\arrow["{h_\ast^\prime}"', from=3-4, to=2-4]
		\end{tikzcd}
	\end{equation}
	where $\eta$, $\epsilon$ are the unit and counit of the adjunction $\mathbf{R}f_\ast^\prime\dashv (f^\prime)^\times$.
	It suffices to show that the vertically composed central $2$-cell
	\begin{equation}
		\label{eq:vert_2_cell_will_be_id}
		% https://q.uiver.app/#q=WzAsNixbMCwwLCJYIl0sWzEsMCwiWCJdLFswLDIsIllee1xccHJpbWVcXHByaW1lfSJdLFsxLDIsIllee1xccHJpbWVcXHByaW1lfSJdLFswLDEsIlheXFxwcmltZSJdLFsxLDEsIlleXFxwcmltZSJdLFs0LDUsImZfXFxhc3ReXFxwcmltZSIsMV0sWzAsMSwiIiwyLHsibGV2ZWwiOjIsInN0eWxlIjp7ImhlYWQiOnsibmFtZSI6Im5vbmUifX19XSxbMiwzLCIiLDIseyJsZXZlbCI6Miwic3R5bGUiOnsiaGVhZCI6eyJuYW1lIjoibm9uZSJ9fX1dLFs0LDAsImdfXFxhc3QiLDFdLFs1LDEsImdfXFxhc3QgZl57XFxwcmltZVxcdGltZXN9IiwxXSxbMyw1LCJoXlxccHJpbWVfXFxhc3QiLDFdLFsyLDQsImZee1xccHJpbWVcXHRpbWVzfWhfKl5cXHByaW1lIiwxXSxbMCw1LCJnXypcXGV0YSIsMCx7InNob3J0ZW4iOnsic291cmNlIjoyMCwidGFyZ2V0IjoyMH0sImxldmVsIjoyfV0sWzQsMywiXFxlcHNpbG9uIGheXFxwcmltZV9cXGFzdCIsMCx7InNob3J0ZW4iOnsic291cmNlIjoyMCwidGFyZ2V0IjoyMH0sImxldmVsIjoyfV1d
		\begin{tikzcd}[sep=large]
			X & X \\
			{X^\prime} & {Y^\prime} \\
			{Y^{\prime\prime}} & {Y^{\prime\prime}}
			\arrow[equals,  from=1-1, to=1-2]
			\arrow["{g_\ast \eta}",  shorten <=2pt, shorten >=2pt, Rightarrow,  from=1-1, to=2-2]
			\arrow["{g_\ast}"{description}, from=2-1, to=1-1]
			\arrow["{f_\ast^\prime}"{description}, from=2-1, to=2-2]
			\arrow["{\epsilon h^\prime_\ast}",  shorten <=2pt, shorten >=2pt, Rightarrow,  from=2-1, to=3-2]
			\arrow["{g_\ast f^{\prime\times}}"{description}, from=2-2, to=1-2]
			\arrow["{f^{\prime\times}h_\ast^\prime}"{description}, from=3-1, to=2-1]
			\arrow[equals,  from=3-1, to=3-2]
			\arrow["{h^\prime_\ast}"{description}, from=3-2, to=2-2]
		\end{tikzcd}
	\end{equation}
	is the identity $2$-cell of $\mathbf{R}g_\ast (f^\prime)^\times\mathbf{R}h^\prime_\ast$ (indeed, the pasted $2$-cell \eqref{eq:lower_star_upper_cross_right_mates} will thus equal \eqref{eq:lower_star_upper_cross_hor_paste}, as desired).
	Writing every functor implicitly as derived and using `$\star$' for whiskering \cite[Remark 1.7.6]{Riehl:26}, the pasted $2$-cell \eqref{eq:vert_2_cell_will_be_id} equals:
	\begin{displaymath}
		\begin{aligned}
			&[(g_\ast f^{\prime\times})\star(\epsilon\star h_\ast^\prime)]
			\circ[(g_\ast\star\eta)\star(f^{\prime\times}h_\ast^\prime)]\\
			&=[g_\ast \star(f^{\prime\times}\star\epsilon\star h_\ast^\prime)]
			\circ[(g_\ast\star\eta\star f^{\prime\times})\star h_\ast^\prime]
			&\textrm{(\cite[Appendix, \S 1, (I),(II),(III)]{Godement:1958})}\\
			&=[g_\ast \star(f^{\prime\times}\star\epsilon)\star h_\ast^\prime]
			\circ[g_\ast\star(\eta\star f^{\prime\times})\star h_\ast^\prime]
			&\textrm{(\cite[Appendix, \S 1, (III)]{Godement:1958})}\\
			&=g_\ast\star
			[(f^{\prime\times}\star\epsilon)\circ(\eta\star f^{\prime\times})]
			\star h^\prime_\ast
			&\textrm{(\cite[Appendix, \S 1, (IV)]{Godement:1958})}\\
			&=g_\ast \star\operatorname{id}_{f^{\prime\times}}\star h^\prime_\ast
			&\textrm{(triangle identity)}\\
			&=\operatorname{id}_{g_\ast f^{\prime\times}h_\ast^\prime},
		\end{aligned}
	\end{displaymath}
	since whiskering an identity $2$-cell gives an identity $2$-cell.
	This finishes the proof of \ref{lem:lower_star_upper_cross_pastes_horizontally}.
\end{proof}
```

### Lem 8.5 (`lem:involution_for_f_perfect`) — Hypotheses can be weakened; alternative proof

* "$f$ flat" can be dropped: flatness is used in the paper only through Example 8.4, and only $f^!\mathcal{O}_X\in D^+_{\operatorname{coh}}(Y)$ is needed, which is Lemma 5.15.
* The canonical morphisms can be compared directly, so Lemma 8.3 (2) $\Rightarrow$ (1) is not needed to pass from "an isomorphism" to the canonical one.

Replacement statement:

```latex
\begin{lemma}
	\label{lem:involution_for_f_perfect}
	Let $f\colon Y \to X$ be a proper morphism of Noetherian algebraic spaces.
	If $E$ is an $f$-perfect pseudocoherent complex on $Y$, then there exists a canonical isomorphism
	\begin{displaymath}
		E \to \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} ( \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(E, f^! \mathcal{O}_{X}) , f^! \mathcal{O}_{X}).
	\end{displaymath}
	In fact, $E$ is derived $f^! \mathcal{O}_{X}$-reflexive.
\end{lemma}
```

Replacement proof:

```latex
\begin{proof}
	By \Cref{prop:stacky_all_coincide}, $E$ is $f$-quasi-perfect.
	By \Cref{rmk:relative_perfects1}, $E$ has bounded cohomology.
	By \Cref{lem:neeman187}, there exists a natural isomorphism $f^\times \to f^!$, and so $f^\times \mathcal{O}_X \cong f^! \mathcal{O}_X$.
	By \Cref{lem:upper_shriek_coherent_cohomology}, $f^! D^+_{\operatorname{coh}}(X)\subseteq D^+_{\operatorname{coh}}(Y)$.
	As $\mathcal{O}_X \in D^+_{\operatorname{coh}}(X)$, it follows that $f^\times \mathcal{O}_X \cong f^! \mathcal{O}_X\in D^+_{\operatorname{coh}}(Y)$.
	Applying \Cref{lem:quasi-perfect_bounded}, $\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}(E, f^\times \mathcal{O}_X) \in D^b_{\operatorname{coh}}(Y)$.
	Then \Cref{prop:ballard_quasi_perfect_involution} shows that the canonical morphism
	\begin{displaymath}
		\nu\colon E \to \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (E,f^\times \mathcal{O}_{X}) , f^\times \mathcal{O}_{X})
	\end{displaymath}
	is an isomorphism.
	Since $E$ and $\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}(E, f^\times \mathcal{O}_X)$ are pseudocoherent and $f^\times \mathcal{O}_X$ is bounded below, \Cref{lem:internal_hom} and \cite[\href{https://stacks.math.columbia.edu/tag/0A8A}{Tag 0A8A}]{StacksProject} identify $\nu$ with the canonical morphism
	\begin{displaymath}
		E \to \operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}} (\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}} (E,f^\times \mathcal{O}_{X}) , f^\times \mathcal{O}_{X}),
	\end{displaymath}
	which is therefore an isomorphism.
	As $E$ and $\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}(E, f^\times \mathcal{O}_X)$ are bounded pseudocoherent complexes, $E$ is derived $f^\times \mathcal{O}_X$-reflexive.
	Derived reflexivity is invariant under replacing $f^\times \mathcal{O}_X$ by an isomorphic object (see the proof of the last claim of \Cref{lem:derived_reflexive_by_covers}), so $E$ is derived $f^! \mathcal{O}_X$-reflexive.
	In particular, the canonical morphism
	\begin{displaymath}
		E \to \operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}} (\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}} (E,f^! \mathcal{O}_{X}) , f^! \mathcal{O}_{X})
	\end{displaymath}
	is an isomorphism.
	As $\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}(E, f^! \mathcal{O}_X)$ is pseudocoherent and $f^! \mathcal{O}_X$ is bounded below, \Cref{lem:internal_hom} and \cite[\href{https://stacks.math.columbia.edu/tag/0A8A}{Tag 0A8A}]{StacksProject} show that this is the canonical morphism $E \to \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} ( \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(E, f^! \mathcal{O}_{X}) , f^! \mathcal{O}_{X})$, which proves the first claim.
\end{proof}
```

### Lem 9.1 (`lem:base_change_relative_formula`) — Hypotheses can be weakened

In the form proved for the base change map $\beta$ of Lemma-Definition 7.15, $Y$ and $Y^\prime$ need only be quasi-compact and quasi-separated, not Noetherian ($X$, $X^\prime$ Noetherian; $f$ proper, flat, of finite presentation). No LaTeX prepared.

### Lem 9.2 (`lem:base_change_relative_dualizing_complex`) — Alternative proof

Lemma 9.1 is not needed: $\beta_\square$ need not be assumed invertible if the compact generator is twisted as $\mathbf{L}(g^\prime)^\ast P_0$ with $\mathbf{R}f_\ast(P_0^\vee\otimes^{\mathbf{L}}E)$ perfect (Lemma 5.7), in place of $\mathbf{R}f_\ast(P\otimes^{\mathbf{L}}E)$, before Lemma 5.13 is applied. No LaTeX prepared.

### Prop 9.3 (`prop:right_adjoint_pullback`) — Please check

A sentence to settle. The last sentence of the statement reads "In particular, the kernel of the right adjoint is a bounded pseudocoherent complex". Read literally, the kernel of the right adjoint is $\mathbf{L}(t^\prime)^\ast K^\prime$ on $Y_1\times_S Y_2\times_S T$, while the proof (Lemmas 5.15 and 5.3) shows that $K^\prime$ on $Y_1\times_S Y_2$ is bounded and pseudocoherent; the two agree for $t=1$. Both readings are true and both are formalized (the one for $\mathbf{L}(t^\prime)^\ast K^\prime$ through Lemma 9.2 and Lemmas 5.15, 5.3 applied to $\mathbf{L}(t^\prime)^\ast K$). To decide: which object is meant, and if it is $\mathbf{L}(t^\prime)^\ast K^\prime$, add a sentence to the proof for general $t$.

### Lem 9.5 (`lem:left_adjoint`) — Hypotheses can be weakened

The lemma holds under the conclusion the paper draws from its hypotheses: $K$ is $p_1$-quasi-perfect, with $p_1$ as in Stacks 0E55 and $Y_1$ quasi-compact. Setup 2.20 and "relatively perfect over $Y_1$" are used only to get there (Corollary 1.4, Lemma 5.7).

Replacement statement:

```latex
\begin{lemma}
	\label{lem:left_adjoint}
	Let $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ be morphisms of algebraic spaces such that $Y_1$ and $Y_1\times_{S} Y_2$ are quasi-compact and quasi-separated and $f^\prime_1$ is quasi-compact and quasi-separated. Suppose $K\in D_{\operatorname{qc}}(Y_1\times_{S} Y_2)$ is pseudocoherent and $f^\prime_2$-quasi-perfect.
	Then $\Phi_K$ admits a left adjoint on $D_{\operatorname{qc}}$.
	In particular, the left adjoint is of the form $\Phi_{K^\prime}$ where $K^\prime := \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (K, (f^\prime_2)^\times \mathcal{O}_{Y_1})$.
\end{lemma}
```

### Lem 10.1 (`lem:fm_cube_pullback_natural_isomorphism`) — Hypotheses can be weakened

What the proof uses is: $f_2^\prime$ flat, and $t_1$, $t^\prime$ quasi-compact and quasi-separated; these follow from Setup 2.20. No LaTeX prepared.

### Prop 10.5 (`prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms`) — Hypotheses can be weakened

The statement holds for every $K,K^\prime\in D_{\operatorname{qc}}$ and every pair of adjunctions $\Phi_K\dashv\Phi_{K^\prime}$, $\Phi_{\mathbf{L}(t^\prime)^\ast K}\dashv\Phi_{\mathbf{L}(t^\prime)^\ast K^\prime}$; "$t$ quasi-affine", "$K\in D^b_{\operatorname{coh}}$ relatively perfect over $Y_2$" and the specific $K^\prime$ of Proposition 9.3 are one way to obtain such adjunctions.

Replacement statement:

```latex
\begin{proposition}
	\label{prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms}
	Let $t\colon T \to S$, $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ be morphisms of algebraic spaces, and consider the commutative diagram \eqref{diag:fm_cube_pullback} obtained by base change along $t$.
	Suppose $f^\prime_1$ and $f^\prime_2$ are flat, and $f^\prime_i$, $g^\prime_i$, $t_i$ for $i=1,2$ and $t^\prime$ are quasi-compact and quasi-separated.
	Let $K,K^\prime\in D_{\operatorname{qc}}(Y_1\times_S Y_2)$, and suppose given adjunctions $\Phi_K\dashv\Phi_{K^\prime}$ and $\Phi_{\mathbf{L}(t^\prime)^\ast K}\dashv\Phi_{\mathbf{L}(t^\prime)^\ast K^\prime}$ on $D_{\operatorname{qc}}$.
	Consider the diagram:
	\begin{displaymath}
		% https://q.uiver.app/#q=WzAsNCxbMCwwLCJEX3tcXG9wZXJhdG9ybmFtZXtxY319KFlfMSkiXSxbMCwxLCJEX3tcXG9wZXJhdG9ybmFtZXtxY319KFlfMikiXSxbMSwwLCJEX3tcXG9wZXJhdG9ybmFtZXtxY319KFlfMVxcdGltZXNfU1QpIl0sWzEsMSwiRF97XFxvcGVyYXRvcm5hbWV7cWN9fShZXzJcXHRpbWVzX1MgVCkiXSxbMCwyLCJcXG1hdGhiZntMfXRfMV4qIl0sWzEsMywiXFxtYXRoYmZ7TH10XzJeXFxhc3QiLDJdLFswLDEsIlxcUGhpX0siLDIseyJvZmZzZXQiOjJ9XSxbMSwwLCJcXFBoaV97S15cXHByaW1lfSIsMix7Im9mZnNldCI6Mn1dLFsyLDMsIlxcUGhpX3tcXG1hdGhiZntMfSh0XlxccHJpbWUpXlxcYXN0IEt9IiwyLHsib2Zmc2V0IjoyfV0sWzMsMiwiXFxQaGlfe1xcbWF0aGJme0x9KHReXFxwcmltZSleXFxhc3QgS15cXHByaW1lfSIsMix7Im9mZnNldCI6Mn1dLFs2LDcsIiIsMix7ImxldmVsIjoxLCJzdHlsZSI6eyJuYW1lIjoiYWRqdW5jdGlvbiJ9fV0sWzgsOSwiIiwyLHsibGV2ZWwiOjEsInN0eWxlIjp7Im5hbWUiOiJhZGp1bmN0aW9uIn19XV0=
		\begin{tikzcd}
			{D_{\operatorname{qc}}(Y_1)} & {D_{\operatorname{qc}}(Y_1\times_ST)} \\
			{D_{\operatorname{qc}}(Y_2)} & {D_{\operatorname{qc}}(Y_2\times_S T).}
			\arrow["{\mathbf{L}t_1^\ast }", from=1-1, to=1-2]
			\arrow[""{name=0, anchor=center, inner sep=0}, "{\Phi_K}"', shift right=2, from=1-1, to=2-1]
			\arrow[""{name=1, anchor=center, inner sep=0}, "{\Phi_{\mathbf{L}(t^\prime)^\ast K}}"', shift right=2, from=1-2, to=2-2]
			\arrow[""{name=2, anchor=center, inner sep=0}, "{\Phi_{K^\prime}}"', shift right=2, from=2-1, to=1-1]
			\arrow["{\mathbf{L}t_2^\ast}"', from=2-1, to=2-2]
			\arrow[""{name=3, anchor=center, inner sep=0}, "{\Phi_{\mathbf{L}(t^\prime)^\ast K^\prime}}"', shift right=2, from=2-2, to=1-2]
			\arrow["\dashv"{anchor=center}, draw=none, from=0, to=2]
			\arrow["\dashv"{anchor=center}, draw=none, from=1, to=3]
		\end{tikzcd}
	\end{displaymath}
	Then, under this diagram, the isomorphism
	coming from \Cref{lem:fm_cube_flat_base_change_natural_isomorphism}
	\begin{displaymath}
		\alpha^{K^\prime}\colon \mathbf{L}t_1^\ast\Phi_{K^\prime}
		\to \Phi_{\mathbf{L}(t^\prime)^\ast K^\prime} \mathbf{L}t_2^\ast
	\end{displaymath}
	has a left mate
	\begin{displaymath}
		\lambda^K\colon \Phi_{\mathbf{L}(t^\prime)^\ast K} \mathbf{L}t_1^\ast \to \mathbf{L}t_2^\ast\Phi_K
	\end{displaymath}
	that is an isomorphism.
\end{proposition}
```

### Lem 10.9 (`lem:equivalences_induced`) — Alternative proof

"Fully faithful on $\operatorname{Perf}$ $\Rightarrow$ fully faithful on $D_{\operatorname{qc}}$" can be proved with the right adjoint $R$ of $\Phi_K$ (the unit at a perfect $P$ is invertible because $\operatorname{Hom}(A,P)\to\operatorname{Hom}(A,R\Phi_KP)$ is $\Phi_K$ on morphisms for perfect $A$; $R$ preserves coproducts by Neeman 1996, Thm. 5.1). Then Lemma 9.5, Theorem 5.18 and Lemma 5.15 are not needed here.

Replacement proof:

```latex
\begin{proof}
	[Proof of \Cref{lem:equivalences_induced}]
	Set $K^\prime := \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (K,(f_1^\prime)^! \mathcal{O}_{Y_2})$ to be the kernel of the integral transform obtained in \Cref{prop:right_adjoint_pullback} which is right adjoint to $\Phi_K$ on $D_{\operatorname{qc}}$.
	We start with full faithfulness.

	As $K$ is relatively perfect over both $Y_i$, \Cref{lem:induced_dbcoh_perf_preservation_upon_pullback_with_t_affine} implies $\Phi_K$ restricts to a functor on $D^b_{\operatorname{coh}}$ and $\operatorname{Perf}$.
	This shows $\eqref{lem:equivalences_induced1} \implies \eqref{lem:equivalences_induced2} \implies \eqref{lem:equivalences_induced3}$.

	Assume \eqref{lem:equivalences_induced3} holds.
	We are in the situation where $\Phi_K$ restricts to a fully faithful functor on $\operatorname{Perf}$.
	Set $\eta\colon 1 \to \Phi_{K^\prime}\circ\Phi_K$ to be the unit of the adjoint pair $\Phi_K$ and $\Phi_{K^\prime}$.
	Let $P\in \operatorname{Perf}(Y_1)$.
	For every $A\in \operatorname{Perf}(Y_1)$, the map
	\begin{displaymath}
		\operatorname{Hom}(A,P) \xrightarrow{\eta_P\circ -} \operatorname{Hom}(A,(\Phi_{K^\prime}\circ\Phi_K)(P))
	\end{displaymath}
	is the composite of $\operatorname{Hom}(A,P) \to \operatorname{Hom}(\Phi_K(A),\Phi_K(P))$, $a\mapsto \Phi_K(a)$, which is bijective by hypothesis, and of the adjunction bijection $\operatorname{Hom}(\Phi_K(A),\Phi_K(P))\cong \operatorname{Hom}(A,(\Phi_{K^\prime}\circ\Phi_K)(P))$.
	As $\operatorname{Perf}(Y_1)$ is closed under shifts, the long exact sequence of $\operatorname{Hom}(A,-)$ applied to a distinguished triangle on $\eta_P$ shows $\operatorname{Hom}(A,\operatorname{cone}(\eta_P))=0$ for all $A\in \operatorname{Perf}(Y_1)$.
	Since $\operatorname{Perf}(Y_1)$ contains a compact generator of $D_{\operatorname{qc}}(Y_1)$, $\operatorname{cone}(\eta_P)\cong 0$; that is, $\eta_P$ is an isomorphism for all $P\in \operatorname{Perf}(Y_1)$.
	Moreover, $\Phi_K$ preserves compact objects, as these coincide with perfect complexes \cite[\href{https://stacks.math.columbia.edu/tag/09M8}{Tag 09M8}]{StacksProject}, and so $\Phi_{K^\prime}$ preserves small coproducts \cite[Theorem 5.1]{Neeman:1996}.

	Consider the strictly full subcategory $\mathcal{T}$ of objects $B\in D_{\operatorname{qc}}(Y_1)$ such that $\eta_B$ is an isomorphism.
	It is a localizing subcategory by \Cref{lem:subcat_where_trinat_is_iso_is_localizing}, as $\Phi_K$ and $\Phi_{K^\prime}$ preserve small coproducts.
	Coupled with the above, $\operatorname{Perf}(Y_1)\subseteq \mathcal{T}$.
	Yet, $D_{\operatorname{qc}}(Y_1)$ is compactly generated, and so \Cref{lem:localizing_iff_cpt_gen} implies $D_{\operatorname{qc}}(Y_1) = \mathcal{T}$.
	Then \cite[\href{https://stacks.math.columbia.edu/tag/07RB}{Tag 07RB}]{StacksProject} says $\Phi_K$ is fully faithful on $D_{\operatorname{qc}}$.

	Next, we prove the case for equivalence.
	By \Cref{lem:equivalence_or_fully_faithful_via_compacts}, $\eqref{lem:equivalences_induced1} \iff \eqref{lem:equivalences_induced3}$.
	From \Cref{cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh}, $\Phi_K$ and $\Phi_{K^\prime}$ restrict to an adjoint pair on $D^b_{\operatorname{coh}}$.

	Assume $\eqref{lem:equivalences_induced1}$ holds.
	The unit and counit the adjoint pair $\Phi_K$ and $\Phi_{K^\prime}$ for objects in $D^b_{\operatorname{coh}}$ remain bounded and pseudocoherent.
	Hence, \cite[\href{https://stacks.math.columbia.edu/tag/07RB}{Tag 07RB}]{StacksProject} yields $\eqref{lem:equivalences_induced1} \implies \eqref{lem:equivalences_induced2}$.

	Next, suppose \eqref{lem:equivalences_induced2} holds.
	Since $\Phi_K$ restricts to a functor on $\operatorname{Perf}$, it is a fully faithful functor on $\operatorname{Perf}$.
	By the fully faithful case, we know that $\Phi_K$ is fully faithful on $D_{\operatorname{qc}}$.
	Set $\mathcal{S}$ to be the strictly full subcategory of $B\in D_{\operatorname{qc}}(Y_2)$ such the counit $\epsilon_B\colon (\Phi_K \circ \Phi_{K^\prime})(B) \to B$ is an isomorphism.
	Then $\mathcal{S}$ is localizing.
	Note that $\epsilon_B$ is a morphism of $D^b_{\operatorname{coh}}(Y_2)$ for all $B\in D^b_{\operatorname{coh}}(Y_2)$.
	It follows that $D^b_{\operatorname{coh}}(Y_2) \subseteq \mathcal{S}$.
	Thus, $\operatorname{Perf}(Y_2)\subseteq \mathcal{S}$, and so \Cref{lem:localizing_iff_cpt_gen} implies $\mathcal{S}=D_{\operatorname{qc}}(Y_2)$.
	Consequently, $\eqref{lem:equivalences_induced2} \implies \eqref{lem:equivalences_induced1}$.

	We prove the last claim.
	Set $\eta\colon 1 \to \Phi_{K^\prime}\circ\Phi_K$ and $\epsilon\colon \Phi_K\circ \Phi_{K^\prime} \to 1$ respectively for the unit and counit.
	For $i=1,2$, choose a compact generator $G_i$ of $D_{\operatorname{qc}}(Y_i)$.
	We claim that $\Phi_K$ is fully faithful (resp.\ an equivalence) if, and only if, $\eta_{G_1}$ is an isomorphism (resp.\ both $\eta_{G_1}$ and $\epsilon_{G_2}$ are isomorphisms).
	To see, let $\mathcal{T}^\prime\subseteq D_{\operatorname{qc}}(Y_1)$ and $\mathcal{S}^\prime\subseteq D_{\operatorname{qc}}(Y_2)$ be the strictly full subcategories where $\eta$ and $\epsilon$ are isomorphisms.
	By \Cref{lem:subcat_where_trinat_is_iso_is_localizing}, $\mathcal{T}^\prime$ and $\mathcal{S}^\prime$ are closed under shifts, iterated cones, and small coproducts (hence, homotopy colimits).
	Hence, \cite[\href{https://stacks.math.columbia.edu/tag/09SN}{Tag 09SN}]{StacksProject} says the condition implies $\mathcal{T}^\prime = D_{\operatorname{qc}}(Y_1)$
	(resp.\ $\mathcal{T}^\prime = D_{\operatorname{qc}}(Y_1)$ and $\mathcal{S}^\prime = D_{\operatorname{qc}}(Y_2)$).
\end{proof}
```

### Prop 10.11 (`prop:descent`) — Alternative proof

* The unit and counit of $\Phi_K\dashv\Phi_{K^\prime}$ can be shown invertible on $D_{\operatorname{qc}}$, and Lemma 10.9 then transfers the conclusion to $D^b_{\operatorname{coh}}$, as in the proof of Proposition 10.12, in place of the argument with cones on $D^b_{\operatorname{coh}}$.
* In part (2), take a finite-type representative of the closed point $f_1(p)\in|S^\prime|$ directly, in place of $t:=f_1\circ s$ and the factorization through $h$.

Replacement proof:

```latex
\begin{proof}
	We first recall some properties satisfied by any morphism $t$ appearing in the statement.
	In \eqref{prop:descent2_closed}, every morphism from a field to $S$ is affine \cite[\href{https://stacks.math.columbia.edu/tag/09TF}{Tag 09TF}]{StacksProject}, and hence quasi-affine.
	By \Cref{thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine}, $\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over each $Y_i \times_{S} T$. By \Cref{prop:right_adjoint_pullback}, $\Phi_K$ and $\Phi_{K^\prime}$, as well as $\Phi_{\mathbf{L}(t^\prime)^\ast K}$ and $\Phi_{\mathbf{L}(t^\prime)^\ast K^\prime}$, form adjoint pairs on $D_{\operatorname{qc}}$. Denote by $\eta$ (resp.\ $\eta^\prime$) the unit and by $\epsilon$ (resp.\ $\epsilon^\prime$) the counit of the adjunction $\Phi_K$ and $\Phi_{K^\prime}$ (resp.\ $\Phi_{\mathbf{L}(t^\prime)^\ast K}$ and $\Phi_{\mathbf{L}(t^\prime)^\ast K^\prime}$) on $D_{\operatorname{qc}}$.
	By \Cref{cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh}, these adjoint pairs restrict to $D^b_{\operatorname{coh}}$. Moreover, \Cref{cor:preservation} implies that $\Phi_K$ and $\Phi_{\mathbf{L}(t^\prime)^\ast K}$ restrict to functors on $\operatorname{Perf}$.
	By \Cref{lem:pseudocoherence_affine_faithfully_flat_cover}, $\mathbf{L}(t^\prime)^\ast K$ is pseudocoherent.
	Hence, by \Cref{prop:stacky_all_coincide}, $K$ and $\mathbf{L}(t^\prime)^\ast K$ have bounded cohomology, so \Cref{lem:equivalences_induced} applies to $K$ over $S$ and to $\mathbf{L}(t^\prime)^\ast K$ over $T$.
	Since $\lambda^K$ and $\alpha^{K^\prime}$ are isomorphisms, \eqref{eq:ff_descent1} and \eqref{eq:ff_descent2} imply that, for $E\in D_{\operatorname{qc}}(Y_1)$ and $A\in D_{\operatorname{qc}}(Y_2)$,
	\begin{equation}
		\label{eq:descent_unit_counit}
		\begin{aligned}
			\mathbf{L}t_1^\ast (\eta_E) \textrm{ is an isomorphism} &\iff \eta^\prime_{\mathbf{L}t_1^\ast E} \textrm{ is an isomorphism},
			\\ \mathbf{L}t_2^\ast (\epsilon_A) \textrm{ is an isomorphism} &\iff \epsilon^\prime_{\mathbf{L}t_2^\ast A} \textrm{ is an isomorphism}.
		\end{aligned}
	\end{equation}

	We start by proving \eqref{prop:descent1}.
	Suppose $\Phi_{\mathbf{L}(t^\prime)^\ast K}$ restricts to a fully faithful functor on $D^b_{\operatorname{coh}}$.
	By \Cref{lem:equivalences_induced}, $\Phi_{\mathbf{L}(t^\prime)^\ast K}$ is fully faithful on $D_{\operatorname{qc}}$, and so $\eta^\prime$ is an isomorphism \cite[\href{https://stacks.math.columbia.edu/tag/07RB}{Tag 07RB}]{StacksProject}.
	Let $E\in D_{\operatorname{qc}}(Y_1)$.
	By \eqref{eq:descent_unit_counit}, $\mathbf{L}t_1^\ast (\eta_E)$ is an isomorphism, that is, $\mathbf{L}t_1^\ast \operatorname{cone}(\eta_E)\cong 0$.
	Since $t$ is faithfully flat, $t_1$ is as well, and so \Cref{lem:faithfully_flat_is_conservative} implies that $\operatorname{cone}(\eta_E)\cong 0$.
	As $E$ was arbitrary, $\eta$ is an isomorphism, and so $\Phi_K$ is fully faithful on $D_{\operatorname{qc}}$ \cite[\href{https://stacks.math.columbia.edu/tag/07RB}{Tag 07RB}]{StacksProject}.
	Hence, by \Cref{lem:equivalences_induced}, $\Phi_K$ restricts to a fully faithful functor on $D^b_{\operatorname{coh}}$.
	If $\Phi_{\mathbf{L}(t^\prime)^\ast K}$ restricts to an equivalence on $D^b_{\operatorname{coh}}$, then by \Cref{lem:equivalences_induced} it is an equivalence on $D_{\operatorname{qc}}$, so $\eta^\prime$ and $\epsilon^\prime$ are isomorphisms.
	The argument above shows $\eta$ is an isomorphism, and the same argument with \eqref{eq:descent_unit_counit} for $\epsilon$ and the faithfully flat morphism $t_2$ shows $\epsilon$ is an isomorphism.
	Thus, $\Phi_K$ is an equivalence on $D_{\operatorname{qc}}$, and so it restricts to an equivalence on $D^b_{\operatorname{coh}}$ by \Cref{lem:equivalences_induced}.

	Lastly we check \eqref{prop:descent2_closed}.
	We prove the claim for full faithfulness.
	Choose any $P\in D^b_{\operatorname{coh}}(Y_1)$.
	Since $\Phi_K$ and $\Phi_{K^\prime}$ restrict to functors on $D^b_{\operatorname{coh}}$, we know that $\operatorname{cone}(\eta_P) \in D^b_{\operatorname{coh}}(Y_1)$.
	Let $t\colon \operatorname{Spec}(k) \to S$ be a finite type representative of a closed point of $|S|$.
	By hypothesis, $\Phi_{\mathbf{L}(t^\prime)^\ast K}$ restricts to a fully faithful functor on $D^b_{\operatorname{coh}}$, and so it is fully faithful on $D_{\operatorname{qc}}$ (see \Cref{lem:equivalences_induced}); that is, $\eta^\prime$ is an isomorphism.
	By \eqref{eq:descent_unit_counit}, $\mathbf{L}t_1^\ast (\eta_P)$ is an isomorphism, and so
	\begin{equation}
		\label{eq:descent_closed_fibre_vanishing}
		\mathbf{L}t_1^\ast \operatorname{cone}(\eta_P) \cong 0.
	\end{equation}
	As $\operatorname{cone}(\eta_P)$ is a bounded pseudocoherent complex, $\operatorname{Supp}(\operatorname{cone}(\eta_P))$ is closed.
	Then properness of $f_1$ implies $f_1(\operatorname{Supp}(\operatorname{cone}(\eta_P))) \subseteq |S|$ is closed.
	Suppose it is nonempty.
	Since $|S|$ is a spectral space \cite[\href{https://stacks.math.columbia.edu/tag/0A4G}{Tag 0A4G}]{StacksProject}, it contains a closed point $s$ of $|S|$.
	Let $t\colon \operatorname{Spec}(k) \to S$ be a finite type representative of $s$ \cite[\href{https://stacks.math.columbia.edu/tag/0H1U}{Tags 0H1U} and \href{https://stacks.math.columbia.edu/tag/06QX}{06QX}]{StacksProject}.
	Choose $q\in \operatorname{Supp}(\operatorname{cone}(\eta_P))$ with $f_1(q)=s$, and a representative $y_0\colon \operatorname{Spec}(\ell_0) \to Y_1$ of $q$.
	As $f_1\circ y_0$ and $t$ both represent $s$, there exist a field $\ell$ and morphisms $a\colon \operatorname{Spec}(\ell) \to \operatorname{Spec}(k)$ and $b\colon \operatorname{Spec}(\ell) \to \operatorname{Spec}(\ell_0)$ with $t\circ a = f_1\circ y_0\circ b$ \cite[\href{https://stacks.math.columbia.edu/tag/03BT}{Tags 03BT} and \href{https://stacks.math.columbia.edu/tag/03BU}{03BU}]{StacksProject}.
	Then $y:=y_0\circ b$ represents $q$, and $f_1\circ y = t\circ a$, so $y$ factors as $y = t_1\circ h$ for a morphism $h\colon \operatorname{Spec}(\ell) \to Y_1 \times_S \operatorname{Spec}(k)$.
	By \eqref{eq:descent_closed_fibre_vanishing},
	\begin{displaymath}
		\mathbf{L}y^\ast \operatorname{cone}(\eta_P) \cong \mathbf{L}h^\ast \mathbf{L}t_1^\ast \operatorname{cone}(\eta_P) \cong 0.
	\end{displaymath}
	By \Cref{lem:support_is_cohomological_for_finite_type_cohomology}, we see that $q\not\in \operatorname{Supp}(\operatorname{cone}(\eta_P))$, which is absurd.
	Therefore, $f_1(\operatorname{Supp}(\operatorname{cone}(\eta_P)))=\emptyset$, and so $\operatorname{Supp}(\operatorname{cone}(\eta_P))=\emptyset$.
	In other words, $\operatorname{cone}(\eta_P)$ is the zero object, which completes the proof for full faithfulness.

	To prove the last claim for an equivalence, the same argument above can be adapted with the counit of the adjoint pair.
	This completes the proof.
\end{proof}
```

### Prop 10.12 (`prop:ascending`) — Alternative proof

The proof can avoid the base-changed right-adjoint kernel $\mathbf{L}(t^\prime)^\ast K^\prime$ (so Proposition 9.3 and Lemma 9.2): test the unit of any right adjoint of $\Phi_{\mathbf{L}(t^\prime)^\ast K}$ on the essential image of $\mathbf{L}t_1^\ast$, which detects zero by Lemma 3.2, using only $\alpha^K$, $\beta^K$ (Lemmas 6.11, 10.1, 10.2).

Replacement proof:

```latex
\begin{proof}
	By \Cref{thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine}, $\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over each $Y_i \times_{S} T$, and it is pseudocoherent by \Cref{lem:pseudocoherence_affine_faithfully_flat_cover}.
	Hence, by \Cref{prop:stacky_all_coincide}, $K$ and $\mathbf{L}(t^\prime)^\ast K$ have bounded cohomology, so \Cref{lem:equivalences_induced} applies to $K$ over $S$ and to $\mathbf{L}(t^\prime)^\ast K$ over $T$.
	By base change, $t_1$ and $t_2$ are quasi-affine.
	Write $\Phi := \Phi_K$ and $\Phi^\prime := \Phi_{\mathbf{L}(t^\prime)^\ast K}$ on $D_{\operatorname{qc}}$, and let $R^\prime$ be a right adjoint of $\Phi^\prime$ on $D_{\operatorname{qc}}$, with unit $\eta^\prime\colon 1 \to R^\prime\circ \Phi^\prime$ and counit $\epsilon^\prime\colon \Phi^\prime\circ R^\prime \to 1$ (for instance, $R^\prime = \mathbf{R}(g^\prime_2)_\ast \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(\mathbf{L}(t^\prime)^\ast K, (g^\prime_1)^\times(-))$, the composite of the right adjoints of $\mathbf{L}(g^\prime_2)^\ast$, $(-)\otimes^{\mathbf{L}}\mathbf{L}(t^\prime)^\ast K$ and $\mathbf{R}(g^\prime_1)_\ast$).

	We use two facts.
	First, for $i=1,2$, the essential image of $\mathbf{L}t_i^\ast$ is closed under shifts and detects zero objects: if $\operatorname{Hom}(\mathbf{L}t_i^\ast B, Y)=0$ for all $B$, then $\operatorname{Hom}(B, \mathbf{R}(t_i)_\ast Y)=0$ for all $B$, so $\mathbf{R}(t_i)_\ast Y\cong 0$, and $Y\cong 0$ by \Cref{lem:quasi-affine_is_conservative}.
	Consequently, a morphism $u\colon X \to X^\prime$ in $D_{\operatorname{qc}}(Y_i\times_S T)$ is an isomorphism as soon as $u\circ -\colon \operatorname{Hom}(A,X) \to \operatorname{Hom}(A,X^\prime)$ is bijective for all $A$ in the essential image of $\mathbf{L}t_i^\ast$; indeed, the long exact sequence of $\operatorname{Hom}(A,-)$ then shows $\operatorname{Hom}(A, \operatorname{cone}(u)) = 0$ for all such $A$.
	Second, by \Cref{lem:fm_cube_flat_base_change_natural_isomorphism,lem:fm_cube_pullback_natural_isomorphism,lem:integral_transform_is_morphism_of_adjoints}, the isomorphisms $\alpha^K$ and $\beta^K$ are mates under the adjunctions $\mathbf{L}t_i^\ast\dashv \mathbf{R}(t_i)_\ast$.
	Hence, by \Cref{lem:morph_adj4}, for $B_0\in D_{\operatorname{qc}}(Y_1)$ and $X\in D_{\operatorname{qc}}(Y_1\times_S T)$, the composite
	\begin{displaymath}
		\operatorname{Hom}(\mathbf{L}t_1^\ast B_0, X)
		\xrightarrow{\Phi^\prime} \operatorname{Hom}(\Phi^\prime \mathbf{L}t_1^\ast B_0, \Phi^\prime X)
		\xrightarrow{(\alpha^K_{B_0})^\ast} \operatorname{Hom}(\mathbf{L}t_2^\ast \Phi B_0, \Phi^\prime X)
		\cong \operatorname{Hom}(\Phi B_0, \mathbf{R}(t_2)_\ast \Phi^\prime X)
	\end{displaymath}
	equals the composite
	\begin{displaymath}
		\operatorname{Hom}(\mathbf{L}t_1^\ast B_0, X)
		\cong \operatorname{Hom}(B_0, \mathbf{R}(t_1)_\ast X)
		\xrightarrow{\Phi} \operatorname{Hom}(\Phi B_0, \Phi \mathbf{R}(t_1)_\ast X)
		\xrightarrow{(\beta^K_{X})_\ast} \operatorname{Hom}(\Phi B_0, \mathbf{R}(t_2)_\ast \Phi^\prime X).
	\end{displaymath}

	Suppose $\Phi_K$ is fully faithful on $D^b_{\operatorname{coh}}$.
	By \Cref{lem:equivalences_induced}, $\Phi$ is fully faithful on $D_{\operatorname{qc}}$.
	As $\alpha^K$ and $\beta^K$ are isomorphisms, the comparison above shows that $\Phi^\prime\colon \operatorname{Hom}(\mathbf{L}t_1^\ast B_0, X) \to \operatorname{Hom}(\Phi^\prime \mathbf{L}t_1^\ast B_0, \Phi^\prime X)$ is bijective for all $B_0$ and $X$.
	Let $X\in D_{\operatorname{qc}}(Y_1\times_S T)$ and $A\cong \mathbf{L}t_1^\ast B_0$ in the essential image of $\mathbf{L}t_1^\ast$.
	The map $\eta^\prime_X\circ -\colon \operatorname{Hom}(A,X) \to \operatorname{Hom}(A, R^\prime \Phi^\prime X)$ is the composite of $\Phi^\prime\colon \operatorname{Hom}(A,X) \to \operatorname{Hom}(\Phi^\prime A, \Phi^\prime X)$ with the adjunction bijection, hence it is bijective.
	By the first fact, $\eta^\prime_X$ is an isomorphism.
	Thus, $\eta^\prime$ is an isomorphism, and $\Phi^\prime$ is fully faithful on $D_{\operatorname{qc}}$ \cite[\href{https://stacks.math.columbia.edu/tag/07RB}{Tag 07RB}]{StacksProject}.
	Hence, \Cref{lem:equivalences_induced} implies that $\Phi_{\mathbf{L}(t^\prime)^\ast K}$ is fully faithful on $D^b_{\operatorname{coh}}$.

	Suppose $\Phi_K$ is an equivalence on $D^b_{\operatorname{coh}}$.
	By \Cref{lem:equivalences_induced}, $\Phi$ is an equivalence on $D_{\operatorname{qc}}$, and by the above $\Phi^\prime$ is fully faithful on $D_{\operatorname{qc}}$.
	Let $Y\in D_{\operatorname{qc}}(Y_2\times_S T)$ and $A\cong \mathbf{L}t_2^\ast B_1$ in the essential image of $\mathbf{L}t_2^\ast$.
	As $\Phi$ is essentially surjective, $B_1 \cong \Phi A_0$ for some $A_0\in D_{\operatorname{qc}}(Y_1)$, and so $A \cong \mathbf{L}t_2^\ast \Phi A_0 \cong \Phi^\prime \mathbf{L}t_1^\ast A_0$ via $\alpha^K_{A_0}$.
	Hence, $A\cong \Phi^\prime A^\prime$ with $A^\prime := \mathbf{L}t_1^\ast A_0$, and the map $\epsilon^\prime_Y\circ -\colon \operatorname{Hom}(\Phi^\prime A^\prime, \Phi^\prime R^\prime Y) \to \operatorname{Hom}(\Phi^\prime A^\prime, Y)$ is the composite of the inverse of $\Phi^\prime\colon \operatorname{Hom}(A^\prime, R^\prime Y) \to \operatorname{Hom}(\Phi^\prime A^\prime, \Phi^\prime R^\prime Y)$, which is bijective, with the adjunction bijection $\operatorname{Hom}(A^\prime, R^\prime Y)\cong \operatorname{Hom}(\Phi^\prime A^\prime, Y)$.
	By the first fact, $\epsilon^\prime_Y$ is an isomorphism.
	Thus, $\epsilon^\prime$ and $\eta^\prime$ are isomorphisms, and $\Phi^\prime$ is an equivalence on $D_{\operatorname{qc}}$.
	Hence, \Cref{lem:equivalences_induced} implies that $\Phi_{\mathbf{L}(t^\prime)^\ast K}$ is an equivalence on $D^b_{\operatorname{coh}}$.
\end{proof}
```

### Lem 11.1 (`lem:ideal_sheaf_relatively_perfect`) — Hypotheses can be weakened

Only "$f$ proper and flat" is needed (the proof uses that $f$ is separated and flat); "Noetherian" can be dropped.

Replacement statement:

```latex
\begin{lemma}
	\label{lem:ideal_sheaf_relatively_perfect}
	Let $f\colon Y \to X$ be proper flat morphism of algebraic spaces.
	Denote by $C_f$ the cone of the unit $\mathcal{O}_{Y \times_{X} Y} \to \mathbf{R} (\Delta_f)_\ast \mathcal{O}_{Y}$ where $\Delta_f\colon Y \to Y \times_{X} Y$ is the diagonal.
	Set $p,q\colon Y \times_{X} Y \to Y$ the canonical morphisms.
	Then $C_f$ is relatively perfect for $p$ and $q$.
\end{lemma}
```

### Prop 11.4 (`prop:derived_pullback_ideal_sheaf`) — Hypotheses can be weakened

No Noetherian hypothesis is needed and $t$ can be arbitrary (the paper: $X$, $T$, $Y$ Noetherian, $t$ affine). No LaTeX prepared.

### Thm 12.3 (`thm:openness_for_equivalence_fullfaithful_dbcoh`) — Alternative proof

Lemma 12.2 is not needed here: compare the arrows (the identity `eq:ff_descent`) instead of identifying $\mathbf{L}t_i^\ast C_i$ with the cones of $\eta^\prime$, $\epsilon^\prime$; step 2 then holds for every representative, and independence of the representative is that of $\mathbf{L}t_i^\ast C_i\cong0$.

Replacement proof:

```latex
\begin{proof}
	By \Cref{sec:base_change_for_adjoints}, there exists $K^\prime\in D^b_{\operatorname{coh}}(Y_1 \times_{S} Y_2)$ such that $\Phi_K$ is a left adjoint of $\Phi_{K^\prime}$ on $D_{\operatorname{qc}}$.
	In fact, the adjoint pair restricts to $D^b_{\operatorname{coh}}$.
	Denote by $\epsilon\colon \Phi_K \circ \Phi_{K^\prime} \to 1$ the counit and $\eta\colon 1 \to \Phi_{K^\prime} \circ \Phi_K$ the unit for this adjunction.
	Choose compact generators $G_i$ for $D_{\operatorname{qc}}(Y_i)$.
	Set $C_1 := \operatorname{cone}(\eta_{G_1})$ and $C_2 := \operatorname{cone}(\epsilon_{G_2})$.
	We claim that
	\begin{displaymath}
		f_1 (\operatorname{Supp}(C_1)) = |S|\setminus \operatorname{fm}(K; Y_1,Y_2,S)
	\end{displaymath}
	and
	\begin{displaymath}
		|S| \setminus \operatorname{FM}(K; Y_1,Y_2,S) = f_1 (\operatorname{Supp}(C_1))  \cup f_2 (\operatorname{Supp}(C_2)) .
	\end{displaymath}
	Since $\Phi_K$ and $\Phi_{K^\prime}$ restrict to an adjoint pair on $D^b_{\operatorname{coh}}$, each $C_1$ and $C_2$ are bounded pseudocoherent.
	Thus, as each $f_i$ is a closed morphism, the desired claim would follow.

	We prove the desired claim. Let $p\in |S|$ and let $t\colon \operatorname{Spec}(k) \to S$ be any representative of $p$.
	Denote by $\epsilon^\prime\colon \Phi_{\mathbf{L} (t^\prime)^\ast K} \circ \Phi_{\mathbf{L} (t^\prime)^\ast K^\prime} \to 1$ the counit and $\eta^\prime\colon 1 \to \Phi_{\mathbf{L} (t^\prime)^\ast K^\prime} \circ \Phi_{\mathbf{L} (t^\prime)^\ast K}$ the unit for the adjoint pair $\Phi_{\mathbf{L} (t^\prime)^\ast K}$ and $\Phi_{\mathbf{L} (t^\prime)^\ast K^\prime}$.
	See \Cref{prop:right_adjoint_pullback}.
	Since $\lambda^K$ and $\alpha^{K^\prime}$ are isomorphisms, \eqref{eq:ff_descent1} and \eqref{eq:ff_descent2} imply that $\mathbf{L} t_1^\ast (\eta_{G_1})$ is an isomorphism if, and only if, $\eta^\prime_{\mathbf{L} t_1^\ast G_1}$ is, and that $\mathbf{L} t_2^\ast (\epsilon_{G_2})$ is an isomorphism if, and only if, $\epsilon^\prime_{\mathbf{L} t_2^\ast G_2}$ is.
	As $\mathbf{L} t_1^\ast C_1$ and $\mathbf{L} t_2^\ast C_2$ are cones of $\mathbf{L} t_1^\ast (\eta_{G_1})$ and $\mathbf{L} t_2^\ast (\epsilon_{G_2})$, it follows that $\mathbf{L} t_1^\ast C_1\cong 0$ if, and only if, $\eta^\prime_{\mathbf{L} t_1^\ast G_1}$ is an isomorphism, and $\mathbf{L} t_2^\ast C_2\cong 0$ if, and only if, $\epsilon^\prime_{\mathbf{L} t_2^\ast G_2}$ is an isomorphism.
	Since $\mathbf{L}t_i^\ast G_i$ are compact generators of $D_{\operatorname{qc}}(Y_i \times_S \operatorname{Spec}(k))$, \Cref{lem:equivalences_induced} gives
	\begin{displaymath}
		\mathbf{L} t_1^\ast C_1 \cong 0 \iff \Phi_{\mathbf{L} (t^\prime)^\ast K} \textrm{ is fully faithful}
	\end{displaymath}
	and
	\begin{displaymath}
		\mathbf{L} t_1^\ast C_1 \cong 0 \textrm{ and }\mathbf{L} t_2^\ast C_2 \cong 0 \iff \Phi_{\mathbf{L} (t^\prime)^\ast K} \textrm{ is an equivalence}.
	\end{displaymath}
	These equivalences hold for every representative $t$ of $p$.

	It remains to show that $\mathbf{L} t_i^\ast C_i \cong 0$ if, and only if, $p\not\in f_i (\operatorname{Supp}(C_i))$; we treat $i=1$.
	The image of $|t|$ is $\{p\}$ and $f_1\circ t_1 = t\circ g_1$, so $|t_1|$ maps $|Y_1\times_S \operatorname{Spec}(k)|$ into $|f_1|^{-1}(p)$.
	Suppose $\mathbf{L} t_1^\ast C_1 \cong 0$, and let $q\in |Y_1|$ with $f_1(q)=p$.
	Choose a representative $y_0\colon \operatorname{Spec}(\ell_0) \to Y_1$ of $q$.
	As $f_1\circ y_0$ and $t$ both represent $p$, there exist a field $\ell$ and morphisms $a\colon \operatorname{Spec}(\ell) \to \operatorname{Spec}(k)$ and $b\colon \operatorname{Spec}(\ell) \to \operatorname{Spec}(\ell_0)$ with $t\circ a = f_1\circ y_0\circ b$ \cite[\href{https://stacks.math.columbia.edu/tag/03BT}{Tags 03BT} and \href{https://stacks.math.columbia.edu/tag/03BU}{03BU}]{StacksProject}.
	Then $y:=y_0\circ b$ represents $q$ and factors as $y = t_1\circ h$ for some $h\colon \operatorname{Spec}(\ell) \to Y_1\times_S \operatorname{Spec}(k)$, so $\mathbf{L}y^\ast C_1 \cong \mathbf{L}h^\ast \mathbf{L}t_1^\ast C_1\cong 0$.
	By \Cref{lem:support_is_cohomological_for_finite_type_cohomology}, $q\not\in \operatorname{Supp}(C_1)$.
	Hence, $p\not\in f_1 (\operatorname{Supp}(C_1))$.
	Conversely, suppose $p\not\in f_1 (\operatorname{Supp}(C_1))$.
	Let $q^\prime \in |Y_1\times_S \operatorname{Spec}(k)|$ with representative $z$.
	Then $t_1\circ z$ represents $|t_1|(q^\prime)$, which lies over $p$, hence not in $\operatorname{Supp}(C_1)$.
	By \Cref{lem:support_is_cohomological_for_finite_type_cohomology}, $\mathbf{L}z^\ast \mathbf{L}t_1^\ast C_1 \cong \mathbf{L}(t_1\circ z)^\ast C_1 \cong 0$.
	As $\mathbf{L}t_1^\ast C_1$ is pseudocoherent (\Cref{lem:pseudocoherence_affine_faithfully_flat_cover}) on the Noetherian algebraic space $Y_1\times_S \operatorname{Spec}(k)$, \Cref{lem:support_is_cohomological_for_finite_type_cohomology} shows $\operatorname{Supp}(\mathbf{L}t_1^\ast C_1)=\emptyset$, that is, $\mathbf{L}t_1^\ast C_1\cong 0$.
	Consequently, $p\in \operatorname{fm}(K; Y_1,Y_2,S)$ if, and only if, $p\not\in f_1 (\operatorname{Supp}(C_1))$, and $p\in \operatorname{FM}(K; Y_1,Y_2,S)$ if, and only if, $p\not\in f_1 (\operatorname{Supp}(C_1))  \cup f_2 (\operatorname{Supp}(C_2))$, which is the claim.
\end{proof}
```

### Cor 12.4 (`cor:deform`) — Alternative proof

Lemma 12.2 applied to the representative $t\circ z$ of $t(q)$ gives the result; the residue fields $\kappa(q)\to\kappa(t(q))$ (Stacks 0EMV), Corollary 6.18, Theorem 10.13 and Proposition 10.11 are not needed beyond their use in Lemma 12.2.

Replacement proof:

```latex
\begin{proof}
	Let $q\in |T|$ and let $z\colon \operatorname{Spec}(k) \to T$ be a representative of $q$.
	Then $t\circ z$ is a representative of $t(q)$.
	For $i=1,2$, there are canonical isomorphisms $(Y_i\times_S T)\times_T \operatorname{Spec}(k)\cong Y_i\times_S \operatorname{Spec}(k)$, under which the cube of \Cref{setup:fm_cube_pullback} for $\mathbf{L}(t^\prime)^\ast K$ and the base change along $z$ is identified with the cube for $K$ and the base change along $t\circ z$, and, by pseudofunctoriality, the derived pullback of $\mathbf{L}(t^\prime)^\ast K$ along the base change of $z$ is identified with the derived pullback of $K$ along the base change of $t\circ z$.
	Hence, the integral transform of $\mathbf{L}(t^\prime)^\ast K$ at $z$ is fully faithful (resp.\ an equivalence) on $D_{\operatorname{qc}}$ if, and only if, the integral transform of $K$ at $t\circ z$ is.

	Suppose $q\in \operatorname{fm}(\mathbf{L}(t^\prime)^\ast K)$, and choose $z$ such that the integral transform of $\mathbf{L}(t^\prime)^\ast K$ at $z$ is fully faithful on $D_{\operatorname{qc}}$.
	Then the integral transform of $K$ at the representative $t\circ z$ of $t(q)$ is fully faithful on $D_{\operatorname{qc}}$, and so $t(q)\in \operatorname{fm}(K)$.
	Conversely, suppose $t(q)\in \operatorname{fm}(K)$, and let $z$ be any representative of $q$.
	By \Cref{lem:independence_for_rep_with_ff_or_eq}, the integral transform of $K$ at the representative $t\circ z$ of $t(q)$ is fully faithful on $D_{\operatorname{qc}}$.
	Hence, the integral transform of $\mathbf{L}(t^\prime)^\ast K$ at $z$ is fully faithful on $D_{\operatorname{qc}}$, and so $q\in \operatorname{fm}(\mathbf{L}(t^\prime)^\ast K)$.
	Thus, the claim follows for full faithfulness.
	The proof for equivalences is similar.
\end{proof}
```

### Lem 12.7 — Hypotheses can be weakened

The lemma holds for every representative of a point (not only the residue-field morphism $t_p$) and for $f_i$ flat only ($S$ Noetherian and $f_i$ proper are not used). No LaTeX prepared.

### Prop 12.8 (`prop:relatively_perfect_locus`) — Please check

**Please check this one: a possible gap in the paper's proof.** For the inclusion $|S|\setminus S_1\subseteq|f_1|(|Y_1|\setminus U)$, the paper applies Proposition 3.12 on the fibre $Y_1^p$ to $\mathbf{L}(t_1^p)^\ast M$. That object is pseudocoherent but need not be bounded, since $t_1^p$ is not flat, and Proposition 3.12 is stated for $D^b_{\operatorname{coh}}$. The replacement proof argues by contrapositive and stays on $Y_1$: if $|f_1|^{-1}(p)\subseteq U$, then $t_1^p$ factors through the open subspace $j\colon U^\prime\to Y_1$ with underlying set $U$ (Stacks 03BZ); $\mathbf{L}j^\ast M\in D^b_{\operatorname{coh}}(U^\prime)$ is perfect by Proposition 3.12, hence $\mathbf{L}(t_1^p)^\ast M$ is perfect and $p\in S_1$.

Also:
* In the Lean proof, $G$ is any compact generator of $D_{\operatorname{qc}}(Y_1\times_S Y_2)$ ($\mathbf{L}(t_p^\prime)^\ast G$ is one since $t_p^\prime$ is quasi-affine), so Lemma 5.4 is not needed, and "relatively perfect iff quasi-perfect" comes from Lemma 5.7 and Proposition 6.2 in place of Theorem 1.3. The LaTeX below keeps the paper's choice of $G_1$, $G_2$ and changes only the inclusion discussed above.
* Openness over $Y_1$ uses only $f_1$ proper and $f_2$ proper and flat; over $Y_2$ only $f_1$ proper and flat and $f_2$ proper. The replacement statement makes the hypotheses explicit (the current statement has none of its own).

Replacement statement:

```latex
\begin{proposition}
	\label{prop:relatively_perfect_locus}
	Let $S$ be a Noetherian algebraic space, and let $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ be proper morphisms of algebraic spaces with $f_2$ (resp.\ $f_1$) flat.
	Let $K\in D^b_{\operatorname{coh}}(Y_1 \times_S Y_2)$.
	Then the collection of $p\in |S|$ such that $\mathbf{L}(t^\prime_p)^\ast K$ is relatively perfect over $Y_1^p$ (resp.\ $Y_2^p$) forms an open subset.
\end{proposition}
```

Replacement proof:

```latex
\begin{proof}
	We prove the case for $Y_1$ because the other is symmetric.
	Denote by $S_1$ the collection of $p\in |S|$ such that $\mathbf{L}(t^\prime_p)^\ast K$ is relatively perfect over $Y_1^p$.
	Choose a compact generator $G_i$ of $D_{\operatorname{qc}}(Y_i)$ for each $i$.
	Since $\mathbf{L}(g_1)^\ast G_1 \otimes^{\mathbf{L}} \mathbf{L}(g_2)^\ast G_2 \in \operatorname{Perf}(Y_1\times_S Y_2)$ and $K$ is bounded pseudocoherent, it follows that
	\begin{displaymath}
		K\otimes^{\mathbf{L}} \mathbf{L} (g_1)^\ast G_1 \otimes^{\mathbf{L}} \mathbf{L}(g_2)^\ast G_2 \in D^b_{\operatorname{coh}}(Y_1 \times_S Y_2).
	\end{displaymath}
	Properness of $g_1$ yields that
	\begin{displaymath}
		M := \mathbf{R}(g_1)_\ast (K\otimes^{\mathbf{L}} \mathbf{L} (g_1)^\ast G_1 \otimes^{\mathbf{L}} \mathbf{L}(g_2)^\ast G_2) \in D^b_{\operatorname{coh}}(Y_1).
	\end{displaymath}
	By \Cref{lem:perfect_locus_open}, the collection $U$ of $y\in |Y_1|$ such that $\mathbf{L}h^\ast M \in D^b_{\operatorname{coh}}(k)$, where $h\colon \operatorname{Spec}(k) \to Y_1$ represents $y$, is an open subset of $|Y_1|$.
	Moreover, $f_1$ being proper implies $|f_1|(|Y_1| \setminus U) \subseteq |S|$ is closed.
	It suffices to show that $|f_1|(|Y_1|\setminus U) = |S| \setminus S_1$.

	Let $p\in |S|$.
	Consider the fibered square
	\begin{displaymath}
		\begin{tikzcd}
			{Y^p_1} &&& {\operatorname{Spec}(\kappa(p))} \\
			\\
			{Y_1} &&& {S.}
			\arrow["{f^p_1}", from=1-1, to=1-4]
			\arrow["{t^p_1}"{pos=0.7}, from=1-1, to=3-1]
			\arrow["{t_p}", from=1-4, to=3-4]
			\arrow["{f_1}"', from=3-1, to=3-4]
		\end{tikzcd}
	\end{displaymath}
	Since $\mathbf{L}(t^p_1 \circ g^p_1)^\ast G_1 \otimes^{\mathbf{L}} \mathbf{L}(t^p_2 \circ g^p_2)^\ast G_2$ is a compact generator (see \Cref{lem:neeman2023cor5_10}), \Cref{thm:stacky_all_coincide} implies $\mathbf{L}(t^\prime_p)^\ast K$ is relatively perfect over $Y^p_1$ if, and only if,
	\begin{displaymath}
		\mathbf{R}(g^p_1)_\ast  \mathbf{L} (t^\prime_p)^\ast (K\otimes^{\mathbf{L}} \mathbf{L} (g_1)^\ast G_1 \otimes^{\mathbf{L}} \mathbf{L}(g_2)^\ast G_2)
	\end{displaymath}
	is perfect.
	By tor-independent base change \cite[\href{https://stacks.math.columbia.edu/tag/08IQ}{Tags 08IQ} and \href{https://stacks.math.columbia.edu/tag/08IR}{08IR}]{StacksProject},
	\begin{displaymath}
		\mathbf{R}(g^p_1)_\ast  \mathbf{L} (t^\prime_p)^\ast (K\otimes^{\mathbf{L}} \mathbf{L} (g_1)^\ast G_1 \otimes^{\mathbf{L}} \mathbf{L}(g_2)^\ast G_2) \cong \mathbf{L}(t^p_1)^\ast M.
	\end{displaymath}
	Hence,
	\begin{equation}
		\label{eq:relatively_perfect_locus_criterion}
		p\in S_1 \iff \mathbf{L}(t^p_1)^\ast M \in \operatorname{Perf}(Y^p_1).
	\end{equation}
	Note that $\mathbf{L}(t^p_1)^\ast M$ is pseudocoherent, but it need not have bounded cohomology as $t^p_1$ is not flat.

	First, we show $|S| \setminus S_1 \subseteq |f_1|(|Y_1|\setminus U)$ by proving the contrapositive.
	Let $p\in |S|$ be such that $p \not\in |f_1|(|Y_1|\setminus U)$; that is, $|f_1|^{-1}(p) \subseteq U$.
	Let $j\colon U^\prime \to Y_1$ be the open subspace whose underlying set of points is $U$ \cite[\href{https://stacks.math.columbia.edu/tag/03BZ}{Tag 03BZ}]{StacksProject}.
	Then $U^\prime$ is a Noetherian algebraic space; in particular, it is quasi-compact and quasi-separated.
	As $j$ is flat, $\mathbf{L}j^\ast M \in D^b_{\operatorname{coh}}(U^\prime)$, and so it is a pseudocoherent object of $D^b_{\operatorname{qc}}(U^\prime)$.
	Let $u\in |U^\prime|$ and $h\colon \operatorname{Spec}(k) \to U^\prime$ be a representative of $u$.
	By \Cref{lem:factor_residual_gerbes}, $j\circ h$ represents $|j|(u)\in U$, so the definition of $U$ gives
	\begin{displaymath}
		\mathbf{L}h^\ast \mathbf{L}j^\ast M \cong \mathbf{L}(j\circ h)^\ast M \in D^b_{\operatorname{coh}}(k).
	\end{displaymath}
	Therefore, \Cref{prop:perfectness} implies $\mathbf{L}j^\ast M$ is perfect.
	Next, $f_1 \circ t^p_1 = t_p \circ f^p_1$ and the image of $|t_p|$ is $\{p\}$, so the image of $|t^p_1|$ is contained in $|f_1|^{-1}(p)\subseteq U$.
	Hence, $t^p_1$ factors through the open subspace $U^\prime$; that is, there is a morphism $v\colon Y^p_1 \to U^\prime$ with $t^p_1 = j\circ v$.
	Consequently,
	\begin{displaymath}
		\mathbf{L}(t^p_1)^\ast M \cong \mathbf{L}v^\ast \mathbf{L}j^\ast M
	\end{displaymath}
	is perfect, being the derived pullback of a perfect complex.
	Thus, $p\in S_1$ by \eqref{eq:relatively_perfect_locus_criterion}.

	Conversely, let $p\in |f_1|(|Y_1|\setminus U)$.
	Choose $q\in |Y_1|\setminus U$ such that $|f_1| (q)=p$.
	By \cite[\href{https://stacks.math.columbia.edu/tag/03H4}{Tag 03H4}]{StacksProject}, there exists $q^\prime \in |Y^p_1|$ such that $|t^p_1| (q^\prime)=q$.
	Indeed, $(q,\{pt\})\in |Y_1| \times_{|S|} |\operatorname{Spec}(\kappa(p))|$ is a lift of $q$ along the natural map $|Y_1| \times_{|S|} |\operatorname{Spec}(\kappa(p))|\to |Y_1|$, through which $|t^p_1|$ factors, and \cite[\href{https://stacks.math.columbia.edu/tag/03H4}{Tag 03H4}]{StacksProject} gives a lift of $(q,\{pt\})$ to $|Y^p_1|$.
	Let $s\colon \operatorname{Spec}(\ell) \to Y^p_1$ be a representative of $q^\prime$.
	By \Cref{lem:factor_residual_gerbes}, $t^p_1 \circ s$ represents $q$.
	Since $q\not\in U$,
	\begin{displaymath}
		\mathbf{L}s^\ast \mathbf{L}(t^p_1)^\ast M \cong \mathbf{L}(t^p_1\circ s)^\ast M \not\in D^b_{\operatorname{coh}}(\ell).
	\end{displaymath}
	The derived pullback of a perfect complex is perfect, and every perfect complex on $\operatorname{Spec}(\ell)$ belongs to $D^b_{\operatorname{coh}}(\ell)$.
	Hence, $\mathbf{L}(t^p_1)^\ast M \not\in \operatorname{Perf}(Y^p_1)$.
	Thus, $p\not\in S_1$ by \eqref{eq:relatively_perfect_locus_criterion}, and so $|f_1|(|Y_1|\setminus U) \subseteq |S| \setminus S_1$.
\end{proof}
```

### Thm 12.9 (`thm:fm_locus_weak_approx`) — Hypotheses can be weakened

In (2), $T$ can be any algebraic space; "Noetherian" is not needed.

Replacement statement:

```latex
\begin{theorem}
	\label{thm:fm_locus_weak_approx}
	Consider proper flat morphisms $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ of Noetherian algebraic spaces.
	Let $E\in D_{\operatorname{coh}}^b(Y_1 \times_{S}  Y_2 )$.
	Then:
	\begin{enumerate}
		\item \label{thm:fm_locus_weak_approx1} $\operatorname{FM}(E)$ is an open subset of $|S|$
		\item \label{thm:fm_locus_weak_approx2} $\operatorname{FM}(E)$ commutes with arbitrary base change: for every morphism $t\colon T \to S$ of algebraic spaces, with induced map $t^\prime$ on the product, $t^{-1}(\operatorname{FM}(E))=\operatorname{FM}(\mathbf{L}(t^\prime)^\ast E)$.
	\end{enumerate}
\end{theorem}
```

### Lem A.1 (`lem:BNP_weak_version_for_glueing`) — Hypotheses can be weakened

The aisle equality $\operatorname{Coprod}(\{G[n]\})=$ (the glued aisle) holds without assuming that a $t$-structure with that aisle exists, and without the hypotheses $\operatorname{Hom}(G^\prime[-n],G^\prime)=0$ for $n\gg0$, $m>0$ and "$G_U$ generates".

Replacement statement:

```latex
\begin{lemma}
	\label{lem:BNP_weak_version_for_glueing}
	Consider a recollement of triangulated categories
	\begin{displaymath}
		\begin{tikzcd}[ampersand replacement=\&]
			{\mathcal{D}_Z} \&\& {\mathcal{D}} \&\& {\mathcal{D}_U}\rlap{ .}
			\arrow["{i_\ast}" description, from=1-1, to=1-3]
			\arrow["{i^!}", bend left=30, from=1-3, to=1-1]
			\arrow["{i^\ast}"', bend right=30, from=1-3, to=1-1]
			\arrow["{j^\ast}" description, from=1-3, to=1-5]
			\arrow["{j_!}"', bend right=30, from=1-5, to=1-3]
			\arrow["{j_\ast}", bend left=30, from=1-5, to=1-3]
		\end{tikzcd}
	\end{displaymath}
	Let $G_U$ be a compact object of $\mathcal{D}_U$. Assume that $\mathcal{D}$ admits a compact generator $G^\prime$ such that $j^\ast G^\prime\in \mathcal{D}_U^{\leq m}$ for some $m\in\mathbb{Z}$ (here, $\mathcal{D}_U^{\leq 0}$ is the aisle of the $t$-structure on $\mathcal{D}_U$ compactly generated by $G_U$).
	There exists a compact generator $G\in \mathcal{D}$, which can be taken to be $G^\prime[m] \oplus j_! G_U$, such that the $t$-structure on $\mathcal{D}$ compactly generated by $G$ is the gluing of the $t$-structure on $\mathcal{D}_Z$ compactly generated by $i^\ast G$ and the $t$-structure on $\mathcal{D}_U$ compactly generated by $G_U$.
	In particular, the glued $t$-structure is in the preferred equivalence class.
\end{lemma}
```

### Lem A.2 (`lem:support_for_pullback`) — Hypotheses can be weakened

None of the hypotheses on $f$, $X$, $Y$, $j$ is used: the inclusion holds for every morphism $f$ and every subset $Z\subseteq|X|$.

Replacement statement:

```latex
\begin{lemma}
	\label{lem:support_for_pullback}
	Let $f\colon Y \to X$ be a morphism of algebraic spaces.
	Let $Z\subseteq |X|$ be a subset.
	Then
	\begin{displaymath}
		\mathbf{L}f^\ast (D_{\operatorname{qc},Z}(X))\subseteq D_{\operatorname{qc},f^{-1}(Z)}(Y).
	\end{displaymath}
\end{lemma}
```

### Lem A.3 (`lem:support_for_pushforward`) — Hypotheses can be weakened

Quasi-compactness of $X$ and of $j$ is not used: the statement holds for every quasi-compact quasi-separated $f$ and every closed $Z$.

Replacement statement:

```latex
\begin{lemma}
	\label{lem:support_for_pushforward}
	Let $f\colon Y \to X$ be a quasi-compact quasi-separated morphism of algebraic spaces.
	Let $Z\subseteq |X|$ be a closed subset. Then
	\begin{displaymath}
		\mathbf{R}f_\ast (D_{\operatorname{qc},f^{-1}(Z)}(Y))\subseteq D_{\operatorname{qc},Z}(X).
	\end{displaymath}
\end{lemma}
```

### Lem A.6 (`lem:etale_nbhd_preferred_class_equivalences`) — Hypotheses can be weakened

The lemma holds for every closed $W\subseteq Z$, not only $W=Z$ (LP26 applies it that way in the proof of Proposition 5.8, with $W=T\cap S$). Of "qcqs algebraic spaces" only this is used: $X$ quasi-separated, $V$ quasi-compact and quasi-separated.

Replacement statement:

```latex
\begin{lemma}
	\label{lem:etale_nbhd_preferred_class_equivalences}
	Consider an elementary distinguished square $j\colon U \to X$ and $f\colon V \to X$ where $X$ is quasi-separated and $V$ is quasi-compact and quasi-separated.
	Set $Z:= |X|\setminus |U|$, and let $W\subseteq Z$ be a closed subset.
	Then the restrictions of $\mathbf{L}f^\ast$ and $\mathbf{R}f_\ast$ yield $t$-exact equivalences:
	\begin{enumerate}
		\item $D_{\operatorname{qc},f^{-1}(W)}(V)$ and $D_{\operatorname{qc},W}(X)$
		\item $D_{\operatorname{qc},f^{-1}(W)}^b(V)$ and $D_{\operatorname{qc},W}^b(X)$.
	\end{enumerate}
\end{lemma}
```

### Lem A.9 (`lem:preferred_eq_class`) — Nothing to change

Nothing to change. "The standard $t$-structure lies in the preferred equivalence class" was formalized as: it is equivalent to every $t$-structure $t_G$ with $t_G^{\geq1}=\{Y\mid\operatorname{Hom}(G[n],Y)=0,\ n\geq0\}$, for every compact generator $G$ (Neeman 2024, Def. 2.10, Rem. 2.11). The existence of the compactly generated $t_G$ (Alonso–Jeremías–Souto) is not part of the formal statement, for a universe reason internal to Lean.

### Lem B.2 (`lem:trans_is_2-cat`) — Hypotheses can be weakened

Nothing in the 2-categorical structure of $\mathbf{Trans}$ uses that $T$ is an autoequivalence: an arbitrary endofunctor suffices. (Optional remark; the paper's $\mathbf{Trans}$ is the full sub-2-category on objects with $T$ an equivalence.)

Replacement statement:

```latex
\begin{lemma}
	\label{lem:trans_is_2-cat}
	Categories $\mathcal{C}$ equipped with an endofunctor $T\colon \mathcal{C} \to \mathcal{C}$, not necessarily an autoequivalence, along with the data from \Cref{def:cat_with_trans} assemble uniquely into a $2$-category $\mathbf{Trans}$ such that $\mathbf{Trans} \to \mathbf{Cat}$ is a $2$-functor.
\end{lemma}
```

### Lem B.4 (`lem:equiv_transadj`) — Hypotheses can be weakened; alternative proof

* The translations $T$, $T^\prime$ can be arbitrary endofunctors.
* (1) $\Leftrightarrow$ (2) $\Leftrightarrow$ (3) $\Leftrightarrow$ (4) can be proved directly from the unit and counit formulas for mates, without Lemma 7.4.

Replacement statement:

```latex
\begin{lemma}
	\label{lem:equiv_transadj}
	Let $(F,\xi)\colon (\mathcal{C},T) \to (\mathcal{C}^\prime,T^\prime)$ and
	$(G,\zeta)\colon (\mathcal{C}^\prime,T^\prime) \to (\mathcal{C},T)$ be $1$-morphisms as in \Cref{def:cat_with_trans}, where $T$ and $T^\prime$ are arbitrary endofunctors of $\mathcal{C}$ and $\mathcal{C}^\prime$, not necessarily autoequivalences.
	Suppose $F\dashv G$ in $\mathbf{Cat}$ with unit and counit $\eta$ and $\epsilon$, respectively.
	The following are equivalent:
	\begin{enumerate}[label=(\arabic*), ref=\thelemma(\arabic*)]
		\item \label[lemma]{lem:equiv_transadj1}
		$(\xi,\zeta^{-1})$ are mates under the diagram
		\begin{equation}
			\label{diag:mates_transadj}
			% https://q.uiver.app/#q=WzAsNCxbMCwwLCJcXG1hdGhjYWx7Q30iXSxbMSwwLCJcXG1hdGhjYWx7Q30iXSxbMCwxLCJcXG1hdGhjYWx7Q31eXFxwcmltZSJdLFsxLDEsIlxcbWF0aGNhbHtDfV5cXHByaW1lIl0sWzAsMSwiVCJdLFsyLDMsIlReXFxwcmltZSIsMl0sWzIsMCwiRyIsMix7ImN1cnZlIjoxfV0sWzAsMiwiRiIsMix7ImN1cnZlIjoxfV0sWzMsMSwiRyIsMix7ImN1cnZlIjoxfV0sWzEsMywiRiIsMix7ImN1cnZlIjoxfV0sWzksOCwiXFxkYXNodiIsMyx7InNob3J0ZW4iOnsic291cmNlIjozMCwidGFyZ2V0IjozMH0sImxldmVsIjoxLCJzdHlsZSI6eyJib2R5Ijp7Im5hbWUiOiJub25lIn0sImhlYWQiOnsibmFtZSI6Im5vbmUifX19XSxbNyw2LCJcXGRhc2h2IiwzLHsic2hvcnRlbiI6eyJzb3VyY2UiOjMwLCJ0YXJnZXQiOjMwfSwibGV2ZWwiOjEsInN0eWxlIjp7ImJvZHkiOnsibmFtZSI6Im5vbmUifSwiaGVhZCI6eyJuYW1lIjoibm9uZSJ9fX1dXQ==
			\begin{tikzcd}[cramped]
				{\mathcal{C}} & {\mathcal{C}} \\
				{\mathcal{C}^\prime} & {\mathcal{C}^\prime\mathrlap{.}}
				\arrow["T", from=1-1, to=1-2]
				\arrow[""{name=0, anchor=center, inner sep=0}, "F"', bend right=30, from=1-1, to=2-1]
				\arrow[""{name=1, anchor=center, inner sep=0}, "F"', bend right=30, from=1-2, to=2-2]
				\arrow[""{name=2, anchor=center, inner sep=0}, "G"', bend right=30, from=2-1, to=1-1]
				\arrow["{T^\prime}"', from=2-1, to=2-2]
				\arrow[""{name=3, anchor=center, inner sep=0}, "G"', bend right=30, from=2-2, to=1-2]
				\arrow["\dashv"{marking, allow upside down}, draw=none, from=0, to=2]
				\arrow["\dashv"{marking, allow upside down}, draw=none, from=1, to=3]
			\end{tikzcd}
		\end{equation}
		\item \label[lemma]{lem:equiv_transadj2}
		$\epsilon$ is transnatural.
		\item \label[lemma]{lem:equiv_transadj3}
		$\eta$ is transnatural.
		\item \label[lemma]{lem:equiv_transadj4}
		The following diagram commutes:
		\begin{displaymath}
			% https://q.uiver.app/#q=WzAsNixbMCwwLCJcXG1hdGhjYWx7Q31eXFxwcmltZShGYyxkKSJdLFswLDEsIlxcbWF0aGNhbHtDfV5cXHByaW1lKFReXFxwcmltZSBGYyxUXlxccHJpbWUgZCkiXSxbMCwyLCJcXG1hdGhjYWx7Q31eXFxwcmltZSAoRl5cXHByaW1lIFRjLFReXFxwcmltZSBkKSJdLFsxLDAsIlxcbWF0aGNhbHtDfShjLEdkKSJdLFsxLDEsIlxcbWF0aGNhbHtDfShUYyxUR2QpIl0sWzEsMiwiXFxtYXRoY2Fse0N9KFRjLEdeXFxwcmltZSBUXlxccHJpbWUgZCkuIl0sWzAsMywiXFxjb25nIl0sWzIsNSwiXFxjb25nIl0sWzAsMSwiVF5cXHByaW1lIiwyXSxbMSwyLCJcXHhpX2NeXFxhc3QiLDJdLFszLDQsIlQiXSxbNCw1LCJcXHpldGFfe2QsXFxhc3R9XnstMX0iXV0=
			\begin{tikzcd}[cramped]
				{\mathcal{C}^\prime(Fc,d)} & {\mathcal{C}(c,Gd)} \\
				{\mathcal{C}^\prime(T^\prime Fc,T^\prime d)} & {\mathcal{C}(Tc,TGd)} \\
				{\mathcal{C}^\prime (F^\prime Tc,T^\prime d)} & {\mathcal{C}(Tc,G^\prime T^\prime d).}
				\arrow["\cong", from=1-1, to=1-2]
				\arrow["{T^\prime}"', from=1-1, to=2-1]
				\arrow["T", from=1-2, to=2-2]
				\arrow["{\xi_c^\ast}"', from=2-1, to=3-1]
				\arrow["{\zeta_{d,\ast}^{-1}}", from=2-2, to=3-2]
				\arrow["\cong", from=3-1, to=3-2]
			\end{tikzcd}
		\end{displaymath}
		\item \label[lemma]{lem:equiv_transadj5} $\eta$ and $\epsilon$ are transnatural and $(F,G,\eta,\epsilon)$ is an adjunction in $\mathbf{Trans}$.
	\end{enumerate}
\end{lemma}
```

### Lem B.5 (`lem:adj_and_equiv_in_trans`) — Hypotheses can be weakened

The translations can be arbitrary endofunctors (the mate of $\xi$ is invertible because the unit and counit are).

Replacement statement:

```latex
\begin{lemma}
	\label{lem:adj_and_equiv_in_trans}
	Let $(F,\xi)\colon (\mathcal{C},T) \to (\mathcal{C}^\prime,T^\prime)$ be a functor of categories with translation.
	\begin{enumerate}[label=(\arabic*), ref=\thelemma(\arabic*)]
		\item \label[lemma]{lem:adj_in_trans}
		$F$ has a right adjoint in $\mathbf{Cat}$ if, and only if, it has a right adjoint in $\mathbf{Trans}$.
		Actually, a right adjoint to $F$ in $\mathbf{Cat}$ promotes to a right adjoint in $\mathbf{Trans}$ in a unique way. Namely,
		suppose $F$ has a right adjoint $G$ in $\mathbf{Cat}$, with unit and counit $\eta$ and $\epsilon$.
		Then there is a unique natural transformation $\zeta\colon GT^\prime\cong TG$ such that $\eta$ and $\epsilon$ are transnatural.
		Thus $(F,\xi)\dashv(G,\zeta)$ in $\mathbf{Trans}$ with unit and counit $\eta$ and $\epsilon$.
		There is a similar statement for left adjoints.
		\item \label[lemma]{lem:equiv_in_trans}
		$F$ is an equivalence in $\mathbf{Cat}$ if, and only if, it is an equivalence in $\mathbf{Trans}$.
		This holds more generally when $T$ and $T^\prime$ are arbitrary endofunctors.
	\end{enumerate}
\end{lemma}
```

### Lem B.7 (`lem:transnat_is_trinat`) — Hypotheses can be weakened

$F$, $G$ need only commute with the shifts; they need not be triangulated.

Replacement statement:

```latex
\begin{lemma}
	\label{lem:transnat_is_trinat}
	Let $(F,\xi),(G,\zeta)\colon (\mathcal{D},T) \to (\mathcal{D}^\prime,T^\prime)$ be $1$-morphisms of categories with translation between triangulated categories, not necessarily triangulated functors.
	A collection of morphisms $\eta_A\colon FA \to GA$, $A\in\mathcal{D}$, defines a trinatural transformation $(F,\xi)\Rightarrow (G,\zeta)$ if, and only if,
	it defines a transnatural transformation $(F,\xi)\Rightarrow (G,\zeta)$.
\end{lemma}
```

### Def B.8 (`def:triang`) — Nothing to change

Nothing to change. $\mathbf{Triang}$ was formalized as a bicategory with the associators and unitors of $\mathbf{Cat}$; strictness was not proved formally. "$\mathbf{Triang}$ is a 2-subcategory of $\mathbf{Trans}$" is rendered as faithfulness of the forgetful 2-functor on 2-morphisms, with Lemma B.7.

### Lem B.10 (`lem:triadjoint_iff_adjoint`) — Hypotheses can be weakened

Uniqueness holds among all commutation isomorphisms $\zeta$ on $G$ for which the unit $\eta$ alone is trinatural; the paper asks that $(G,\zeta)$ be triangulated and that both $\eta$ and $\epsilon$ be trinatural. (Recall also the typo you confirmed earlier: the displayed "$(G,\zeta)\dashv(F,\xi)$" should read "$(F,\xi)\dashv(G,\zeta)$".)

Replacement statement:

```latex
\begin{lemma}
	Let $(F,\xi)$ be a triangulated functor of triangulated categories.
	\begin{enumerate}[label=(\arabic*), ref=\thelemma(\arabic*)]
		\item \label[lemma]{lem:triadjoint_iff_adjoint}
		$F$ has a right adjoint in $\mathbf{Cat}$ if, and only if, it has a right adjoint in $\mathbf{Triang}$.
		Actually, a right adjoint to $F$ in $\mathbf{Cat}$ promotes to a right adjoint in $\mathbf{Triang}$ in a unique way.
		Namely, let $G$ be a right adjoint to $F$ in $\mathbf{Cat}$ with unit $\eta\colon \operatorname{id} \to GF$ and counit $\epsilon\colon FG \to \operatorname{id}$.
		Then there is a unique natural isomorphism $\zeta\colon GT\cong TG$ such that $\eta$ is trinatural.
		Moreover, $(G,\zeta)$ is a triangulated functor and $\epsilon$ is trinatural.
		Therefore, $(G,\zeta)\dashv(F,\xi)$ in $\mathbf{Triang}$ with unit and counit $\eta$ and $\epsilon$.
		There is a similar statement for left adjoints.
		\item \label[lemma]{lem:triequiv_iff_equiv}
		$F$ is an equivalence in $\mathbf{Cat}$ if, and only if, it is an equivalence in $\mathbf{Triang}$.
	\end{enumerate}
\end{lemma}
```

## LP26

### Lem 5.6 (`lem:perf_vanishing`) — Hypotheses can be weakened

The generation hypothesis on $G^\prime$ is not used: the vanishing holds for every compact object of $D_{\operatorname{qc},T}(X)$.

Replacement statement:

```latex
\begin{lemma}
	\label{lem:perf_vanishing}
	Let $X$ be a quasi-compact quasi-separated algebraic space.
	Choose $S\subseteq |X|$ closed with quasi-compact complement.
	If $G^\prime$ is a compact object of $D_{\operatorname{qc},S}(X)$, then $\operatorname{Hom}(G^\prime,G^\prime[n])=0$ for $n\gg 0$.
\end{lemma}
```

### Lem 5.7 (`lem:qcqs_open_pushforward`) — Hypotheses can be weakened

$U$ and $X$ need not be quasi-separated, $U$ need not be quasi-compact, and $V$ can be any open subset.

Replacement statement:

```latex
\begin{lemma}
	\label{lem:qcqs_open_pushforward}
	Let $j\colon U \to X$ be a quasi-compact open immersion of algebraic spaces with $X$ quasi-compact. Then
	$\mathbf{R}j_\ast\colon D_{\operatorname{qc}}(U) \to
	D_{\operatorname{qc}}(X)$ preserves small coproducts.
	There is an integer $r\geq 0$ such that
	\begin{displaymath}
		\mathbf{R}j_\ast D^{\leq 0}_{\operatorname{qc}}(U)
		\subseteq D^{\leq r}_{\operatorname{qc}}(X).
	\end{displaymath}
	For any open subset $V\subseteq |U|$, the same
	statements hold for the restricted functor
	$\mathbf{R}j_\ast\colon D_{\operatorname{qc},|U|\setminus V}(U) \to
	D_{\operatorname{qc},|X|\setminus V}(X)$.
\end{lemma}
```
