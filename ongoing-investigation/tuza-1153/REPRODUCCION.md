# Reproducción del descenso escrito 1167 → 1153

El punto de partida es el resultado universal **1167**, commit
`586c9b97f254673b85db7de24123afa74988a5d6` de `jtraverso/tuza`.
La ventana nueva es **1153–1166**. Las catorce cartas pasaron ambos lectores
racionales y `verificar_cierre.py` comprobó la cobertura completa: 140
vértices, 38.453.520 comparaciones por lector y 945.796 pares residuales.
El certificado completo es `resultado1153/CERTIFICADO-1153.json`.
La formalización integral Lean permanece **OPEN**.

## Insumos y disposición

El paquete compacto conserva las rutas del árbol 1167. Las matrices grandes,
las cartas físicas y los catálogos binarios se regeneran. Son necesarias las
tres entradas históricas siguientes:

| Archivo | SHA-256 |
|---|---|
| `Tuza_split_1420_reproduccion.zip` | `a9de5e4f13e05138d66413bf037cfeeb8b4714c20e5a018eaa1c27cd7e3fe04f` |
| `Tuza_split_1240_suplemento.zip` | `a280c8b1f175ff3148939e1dd5158694ebcdbebc4b4ff3fd3133fc930b678630` |
| `Tuza_split_1400_suplemento.zip` | `1b9a44491f8f1aae8eb5e199389ff192696cb0a0a86b5f65b9c7913aa82a2a49` |

El árbol compacto 1167 procede del ZIP con SHA-256
`5dbbc9da4fbae5b0fb7149a09483e6c11fa2f2fb3cb3acc87ed7289619128038`.
Su contenido se incluye en el paquete integrado; ese ZIP no es un cuarto
insumo. Todas las rutas son relativas a una raíz común con `bootstrap/`,
`pipeline/`, `descenso1167/`, `resultado1167/` y `descenso1153/`.

Se requieren Python 3.11 o posterior, NumPy y un compilador C++17. Las
aserciones deben estar activadas. SciPy/HiGHS se usa sólo para buscar pesos;
no interviene en la aceptación racional de candidatos ya archivados.

## Preparación

Desde una raíz nueva, colocar los tres ZIP en `inputs/` y ejecutar:

```bash
python3 -B bootstrap/reproducir_completo.py \
  --etapas fuentes autonomo columnas duplicados momentos semillas perfiles perfiles_medias mapas
```

La preparación reconstruye catálogos, ambos lectores, columnas, mapas de
colisión, momentos y perfiles medios/altos. No repite las búsquedas previas.
Las cartas altas nuevas se apoyan en las aceptadas en 1167; sus semillas
intermedias se regeneran en orden antes de instalar los precios nuevos.

## Coordinadores

```bash
python3 -B descenso1153/reproducir.py --plan
python3 -B descenso1153/reproducir.py --comprobar
python3 -B descenso1153/reproducir.py
```

`--comprobar` y la ejecución completa requieren los catorce candidatos
aceptados. Fallan si faltan cartas. `--plan` muestra la secuencia sin escribir
productos físicos. No declara que esa secuencia haya sido ejecutada de nuevo
desde una raíz vacía.

| Etapa | Operación |
|---|---|
| `base` | Autentica las dependencias heredadas y los candidatos disponibles. |
| `techo` | Repite 5.493 comprobaciones racionales; excluye 156 pares. |
| `tablas` | Reconstruye los donantes y mezclas exigidos por las cartas aceptadas. |
| `semillas` | Regenera las bases altas de 1167 y después las de 1153. |
| `precios` | Repite las ejecuciones dirigidas y verifica las curvas basales. |
| `curvas` | Reconstruye 13 tablas basales y los refuerzos seleccionados. |
| `cartas` | Ejecuta 28 lectores físicos, con los topes/créditos de sus recibos. |
| `cotejo` | Comprueba prefijo, bandas superiores y cobertura universal. |

El coordinador permite seleccionar etapas mediante `--etapas`, respetando
sus dependencias. Restaura fuentes limpias de los lectores antes de aplicar
los parches de cada carta. Los registros quedan en `reproduccion-logs/`.

## Curvas, topes y selección de versiones

La malla 4096 utiliza los comparadores 1153, 1162, 1169, 1170, 1176, 1179,
1183, 1537, 1546 y 1548. La malla 32768 utiliza 1182 y 1183. Los doce casos
basales conservan 9.348 desigualdades racionales y trece tablas físicas.

`auditoria/reproducir_refuerzos.py` reproduce, sin búsqueda, los momentos
adicionales, las ocho anclas, sus tablas altas y el nuevo tope/crédito de
02b con comparador 1183. La opción `--with-anclas10` incluye las dos anclas
adicionales si sus recibos ya están disponibles. Los recibos de cada carta
determinan la versión consumida; el crédito completo sustituye al anterior
del mismo perfil, sin aplicar de nuevo el descuento uniforme.

```bash
python3 -B descenso1153/auditoria/reproducir_refuerzos.py --plan
python3 -B descenso1153/auditoria/reproducir_refuerzos.py --with-anclas10
```

Los generadores por bloques y por ciclos deben coincidir en las 274.668
entradas de cada tabla. En 02b, el cambio de tope exige el certificado de
los seis vértices y la mezcla física exacta. El intento de usar 1184 en 04
se archiva como descartado y no forma parte de la reproducción aceptada.

## Alcance de los verificadores

`verificar_parcial.py` conserva el checkpoint histórico de trece cartas.
`verificar_cierre.py` produjo el certificado universal al comprobar las
catorce cartas positivas y la cobertura de todos los pares.
La comprobación ligera de registros no sustituye la reconstrucción de las
tablas ni los lectores físicos.

Las variantes nuevas de estrellas se mantienen aisladas en
`estrellas_positivas/` y `estrellas_ahlswede_katona/`. El lector exige el
instalador y su certificado explícitos. La variante AK exige además
`--star-upper`, comprueba los dos recuentos del máximo de grados al cuadrado
y todos los pares enteros de su recibo. El teorema extremal de 1978 es una
dependencia matemática publicada; las enumeraciones no lo vuelven a probar.
02b utiliza tres estrellas positivas AK y una escala física común de
4506271/4395771. Sus dos lectores exactos aceptan seis vértices. Las demás
familias de búsqueda sólo se incorporan si sus coeficientes son activos en
un candidato que ha pasado ambas lecturas.

El lector independiente de 02b requiere `altas/factorizar_ocho.py`. Este
parche extrae el máximo divisor común de los pesos de las filas de ocho
posiciones antes del producto int64, conserva la guarda de desbordamiento
para los pesos reducidos y recupera el factor con enteros arbitrarios.
`altas/controles_ocho/` conserva las fuentes antes/después, el insumo íntegro
y 819 igualdades exactas a escala uno, más 819 tras multiplicar por 4395771.
La salida completa coincide con la del lector primario sin ese parche.

El coordinador alto conserva la reproducción del checkpoint de cinco cartas:

```bash
python3 -B descenso1153/altas/reproducir_altas.py --parcial --plan
python3 -B descenso1153/altas/reproducir_altas.py --parcial --ejecutar
```

`altas/ARCHIVOS-ACEPTACION-PARCIAL.json` fija los archivos pequeños necesarios
para esa aceptación, incluidos los registros exactos y los controles del
parche. La modalidad parcial conserva el estado histórico con 04 abierta.
La aceptación completa se reproduce con:

```bash
python3 -B descenso1153/altas/reproducir_altas.py --plan
python3 -B descenso1153/altas/reproducir_altas.py --ejecutar
```

`altas/ARCHIVOS-ACEPTACION.json` autentica los 85 archivos de la aceptación
completa de las seis cartas altas. `altas/REPRODUCCION-COMPLETA.plan`
conserva los doce comandos de lectura exacta. El comprobador de dependencias
del coordinador general también pasó; no se declara una nueva ejecución
integral desde una raíz vacía.

Los refuerzos usados en 04 se reproducen desde `intercambio30/` y
`mezcla_orden/`. La receta racional de esta última carpeta se conserva antes
de tabular: cada orden usa la misma mezcla en todos los tipos. La carta
final utiliza el donante `j1225i30d-ordp05`, la escala física
104586089/100000000 y la escala cut5 257740433/250000000. La malla entera
común es 500000000. Ambos lectores aceptaron sus 19 vértices con mínimo
exacto positivo, aproximadamente 5,0270718319719875e-8.

La variante de momentos acoplados se encuentra en `estrellas23_acopladas/`.
Las familias `cinco_estrella3` y `cinco_estrella23` tuvieron coeficientes cero
en la solución final; se retiraron del candidato canónico tras comprobar
549.336 igualdades exactas. Se conservan como herramientas de investigación.

La búsqueda flotante propone coeficientes. Un estado del optimizador, una
mejora media de crédito o un error numérico de HiGHS no certifican una banda.
Los candidatos finales se redondean a enteros y se releen con fracciones
exactas. Las proporciones físicas, las huellas y los dominios son parte de
la aceptación.

El antecesor residual fuerte desde 1167, el prefijo histórico desde 896 y
la existencia publicada de los diseños siguen siendo dependencias. La
formalización integral **Lean permanece OPEN**. No hay publicación ni
freeze formal de este trabajo.
