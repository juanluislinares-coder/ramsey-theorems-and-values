# Teoremas y valores exactos para números de Ramsey de libros y de K_{2,n}

Juan Luis Linares O. · ORCID 0009-0007-6510-8409 · trabajo hecho con S1N · versión 1.1, 30 de diciembre de 2026

La versión 1.1 corrige una frase del documento principal: de R(B_75, B_76) sólo sabemos que está entre 301 y 303.
La versión 1 decía «302 o 303». No cambia ningún teorema, valor, coloración ni archivo de Lean.

Este paquete reúne los teoremas que obtuvimos sobre dos familias de números de Ramsey y los valores exactos que resolvimos
con cada uno. Todos llevan (*): no sabemos si son originales o si otras personas ya los habían demostrado. No hallamos
publicado el conjunto, pero no podemos asegurar que no lo esté. El artículo dice qué parte es de quién.
Un artículo aparte, sobre una ecuación matricial para los números de Ramsey de libros, está en preparación y no se incluye.

| Casilla en el artículo | Valores | Qué quiere decir |
|---|---|---|
| verde | 83 | no hallamos una determinación anterior (37 parejas de libros, 46 tamaños de K_{2,n}) |
| azul | 38 | ya resueltos por otros, con una nota que nombra al autor |
| gris | 3 | no pudimos compararlos con un artículo de 2002 |

De los 83 verdes, 70 están demostrados aquí en Lean 4. Los otros 13 dependen además de matrices ya publicadas por otros.

| Archivo | Contenido |
|---|---|
| theorems_es.pdf, theorems.pdf | el documento principal: teoremas, créditos y la lista de valores en colores |
| proofs_es.pdf, proofs.pdf | [D], demostraciones de los resultados sobre K_{2,n} |
| lean/ | los archivos de Lean 4 (lean/TruthMines es de Truth Mines, licencia MIT, adaptado) |
| witnesses/ | las coloraciones: 66 parejas de libros y 6 tamaños de K_{2,n} |
| verify_books.py, verify_k2n.py | recuentan cada coloración sin Lean: 66 parejas de libros; 33 tamaños de K_{2,n} |
| check_lean.py | compila los archivos de Lean y repite cada demostración con leanchecker |

## Cómo comprobarlo

    shasum -a 256 -c SHA256SUMS.txt
    python3 verify_books.py
    python3 verify_k2n.py
    python3 check_lean.py /ruta/al/proyecto lean salida

El último pide Lean 4.29.1 y un proyecto con Mathlib en la revisión 5e932f97dd25 ya compilado. Toma unos diez minutos y
hasta 6 GB de memoria por proceso.

## Límites

Ninguna persona ajena ha revisado estos resultados. No pudimos leer completos el artículo de R. Lortz e I. Mengersen,
Utilitas Math. 61 (2002), 87-95, ni la tesis de R. Lortz (1999). Si conoce un antecedente, avísenos: lo citaremos.
No se incluye el código de búsqueda de S1N, una inteligencia artificial de optimización creada por el autor.
Se usaron los asistentes Claude y OpenAI Codex (GPT). Licencia: CC BY 4.0, salvo lean/TruthMines (MIT).
