# Projeto de Formalização em Isabelle da Disciplina de Formalismos Matemáticos da Computação

Formalização em Isabelle/HOL de resultados dos livros *Term Rewriting and All That*, de Franz Baader e Tobias Nipkow, e *Advanced Topics in Term Rewriting*, de Enno Ohlebusch. A parte de sistemas de redução abstratos (Capítulo 2, incluindo comutação e redução módulo uma equivalência) combina os dois livros; termos e álgebra universal (Capítulo 3), relações de reescrita e unificação (Capítulo 4), terminação (Capítulo 5) e confluência (Capítulo 6) seguem Baader e Nipkow, com o método dos pares dependentes de Ohlebusch (Seção 5.4), culminando no Teorema de Birkhoff, na confluência de sistemas ortogonais e no Teorema do Fecho Paralelo de Huet.

## Principais resultados

| Referência | Resultado | Nome na formalização |
|---|---|---|
| Cap. 2 (König) | Lema de König: em uma relação finitamente ramificada e acíclica, terminação equivale à finitude das árvores de redução | `Konig` |
| Lema 2.7.2 (Newman) | Lema de Newman: toda relação terminante e localmente confluente é Church–Rosser (confluente) | `newman_lemma` |
| Teorema 2.3.12 | Boa fundação (e ordem parcial) da extensão multiconjunto `≻_mul` | `well_founded_mul_ext`, `mul_ext_partial_ordering` |
| Lemas 2.4.4, 2.4.7 | Lema de Hindley–Rosen e Lema do pedido de Rosen para união de relações | `hindley_rosen`, `request_lemma` |
| Ohlebusch 2.5.10, 2.5.11 | Comutação por reduções rotuladas e critério `SLCON_~ + SCOH_~ ⇒ CR_~` | `labelled_commutes_mod`, `SLCON_SCOH_imp_CR_mod` |
| Ohlebusch 2.5.12 (Huet) | Terminação, confluência local e coerência local implicam Church–Rosser módulo `~` | `SN_LCON_LCOH_imp_CR_mod` |
| Teorema 3.1.12 | Caracterização de `↔*_E` como menor fecho equacional e equivalência com `E ⊢ s ≈ t` | `conv_equational_closure`, `derivable_iff_conv` |
| Teoremas 3.4.2, 3.5.6 | Liberdade da álgebra de termos `T(Σ, X)` e do quociente `T(Σ, X)/≈_E` na variedade `V(E)` | `term_algebra_free`, `free_quotient_free` |
| Teorema 3.5.14 | Teorema de Birkhoff — completude da lógica equacional (`E ⊢ s ≈ t ⟺ E ⊨ s ≈ t`) | `birkhoff`, `derivable_iff_eq_theory` |
| Teorema 4.5.8 | Existência de unificadores mais gerais (mgu) | `mgu_exists` |
| Lema 5.1.8 | Não terminação de SRTs finitos com lados direitos fechados | `right_ground_nonterminating_iff` |
| Teorema 5.2.3 | Um SRT termina sse está contido em alguma ordem de redução | `terminating_iff_reduction_order` |
| Teorema 5.3.3; Lema 5.3.7 | Ordens de interpretação e ordens polinomiais são ordens de redução | `interp_order_reduction_order`, `poly_order_reduction_order` |
| Teorema 5.4.6 (Kruskal) | O mergulho homeomórfico é uma boa quase-ordem sobre `T(Σ, X)` com `Σ`, `X` finitos | `kruskal`, `kruskal_wpo` |
| Lema 5.4.7; Teorema 5.4.8 | Ordens de simplificação contêm o mergulho e são bem fundadas (assinatura finita) | `simplification_order_emb`, `simplification_order_no_chain`, `simplification_order_terminating` |
| Teorema 5.4.14 | A ordem lexicográfica de caminhos é uma ordem de simplificação (terminação de Ackermann, Ex. 5.4.15) | `lpo_simplification_order`, `R_ack_terminating` |
| Teorema 5.4.20 | A ordem de Knuth–Bendix é uma ordem de simplificação | `kbo.kbo_simplification_order` |
| Ohlebusch 5.4.9 | Um SRT termina sse não há cadeia infinita de pares dependentes | `terminating_iff_no_chain` |
| Ohlebusch 5.4.10 | Critério de terminação por quase-ordens de redução sobre regras e pares dependentes | `terminating_iff_quasi_reduction_ordering` |
| Ohlebusch 5.4.13, 5.4.14 | Critérios por ciclos do grafo de dependência (SRTs finitos) | `terminating_iff_no_cycle_chain`, `terminating_iff_cycle_quasi_reduction_orderings` |
| Ohlebusch 5.4.16, 5.4.17, 5.4.19 | Filtragem de argumentos e critérios com o grafo de dependência e o grafo estimado | `afs_constraints`, `terminating_iff_afs_solvable`, `terminating_iff_afs_solvable_EDG` |
| Teorema 6.1.1 | Redução do problema da palavra para termos fechados à confluência de SRTs | `confluence_reduction` |
| Lema 6.2.3; Teorema 6.2.4 | Lema e Teorema dos Pares Críticos | `critical_pair_lemma`, `critical_pair_theorem` |
| Corolários 6.2.5, 6.2.6 | Critério de confluência por pares críticos e formas normais em SRTs terminantes | `terminating_confluent_iff_CP_joinable`, `terminating_confluent_iff_CP_normal_forms` |
| Teorema 6.3.3 | Lema da Confluência Forte (Huet) | `strong_confluence_lemma` |
| Teorema 6.3.10; Corolário 6.3.11 | Propriedade do diamante de `⇉` em SRTs ortogonais e confluência de todo SRT ortogonal | `orthogonal_par_rstep_diamond`, `orthogonal_imp_confluent` |
| Teorema 6.4.8; Corolário 6.4.9 | Teorema do Fecho Paralelo (Huet) e confluência de SRTs lineares à esquerda e paralelamente fechados | `parallel_closure_theorem`, `left_linear_parallel_closed_imp_confluent` |

## Estrutura

As teorias ficam em `thys/` (sessão `Formalismos`, sobre `HOL` e `HOL-Library`):

| Teoria | Conteúdo | Referência |
|---|---|---|
| `Relations` | Relações binárias, composição e fechos | — |
| `Reduction_Systems` | Sistemas de redução abstratos | Cap. 2 |
| `Partial_Orders` | Ordens | Cap. 2 |
| `Multisets`, `Multisets_WF` | Naturais estendidos, multiconjuntos e boa fundação da extensão multiconjunto | Cap. 2 |
| `Commutation` | Propriedade do diamante e comutação | Seção 2.4 |
| `Reduction_Modulo` | Redução módulo uma equivalência | Ohlebusch, Seção 2.5 |
| `Terms` | Termos, posições e substituições | Seção 3.1 |
| `Term_Rewriting` | Relação de redução, relações de reescrita e SRTs | Seções 3.1, 4.2 |
| `Universal_Algebra` | Lógica equacional, álgebras, álgebras livres e Teorema de Birkhoff | Seções 3.1–3.5 |
| `Unification` | Existência de unificadores mais gerais | Seção 4.5 |
| `Termination` | Subtermos, SRTs com lados direitos fechados e ordens de redução | Seções 5.1.2, 5.2 |
| `Interpretation_Method` | Ordens de interpretação e ordens polinomiais | Seção 5.3 |
| `Kruskal` | Boas quase-ordens, mergulho homeomórfico e Teorema de Kruskal | Seção 5.4 |
| `Simplification_Orders` | Ordens de simplificação e ordens polinomiais sobre os reais | Seções 5.4, 5.4.1 |
| `LPO` | Ordem lexicográfica de caminhos | Seção 5.4.2 |
| `KBO` | Ordens de Knuth–Bendix | Seção 5.4.4 |
| `Dependency_Pairs` | Pares dependentes, grafos de dependência e filtragem de argumentos | Ohlebusch, Seção 5.4 |
| `Confluence` | Pares críticos, linearidade, redução paralela e sistemas ortogonais | Seções 6.1–6.4 |
| `Parallel_Closed` | Sistemas paralelamente fechados | Seção 6.4 |

O documento `document/formalismos.pdf` apresenta, em português, os resultados e provas de todas as teorias, organizados pelos capítulos do livro, com sumário, figuras em TikZ e bibliografia. Ao lado dos enunciados indica o número correspondente no livro e, nos resultados principais, o nome do fato na formalização, com link para o GitHub (assim como links para cada teoria na tabela da introdução). Na parte de confluência, a redução paralela é definida como na Definição 6.3.7 (contração simultânea num conjunto de posições paralelas), e os Teoremas 6.3.10 e 6.4.8 são provados cortando o termo nas posições mais externas dos dois passos (`outermost`), fechando a bifurcação em cada pedaço — em que um dos passos contrai a raiz — e recombinando os resultados (`par_peak_outermost`).

## Como verificar

Com o Isabelle2025-2 instalado, abra as teorias no Isabelle/jEdit:

```sh
isabelle jedit -d thys thys/Parallel_Closed.thy
```

Para verificar a sessão inteira em lote:

```sh
isabelle build -D thys
```

## Como gerar o documento

O documento fica em `document/`:

| Arquivo | Conteúdo |
|---|---|
| `formalismos.tex` | arquivo principal: título, resumo, sumário, capítulos e bibliografia |
| `preambulo.tex` | pacotes, macros e ambientes de teoremas |
| `capitulos/` | um arquivo por capítulo (`1-introducao.tex` … `6-confluencia.tex`) |
| `referencias.bib` | referências (livros e bibliotecas do Isabelle) |
| `estilo/` | modelo de documentos da UnB (`template-unb.sty` e logotipo) |
| `isa_links.py`, `isa-links.tex` | gerador dos links para as teorias e o arquivo gerado |
| `.latexmkrc` | configuração do `latexmk`: auxiliares em `build/`, PDF copiado para `formalismos.pdf` |

```sh
cd document
python3 isa_links.py        # atualiza isa-links.tex com os links para as teorias
latexmk                     # gera formalismos.pdf
```

Rode `isa_links.py` sempre que as teorias mudarem, para que os links apontem para as linhas corretas.

## Uso de assistentes de IA

O desenvolvimento das teorias e do documento contou com agentes de IA: Claude (no Claude Code, da Anthropic) e Gemini (no Google Antigravity).
