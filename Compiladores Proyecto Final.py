import tkinter as tk
from tkinter import ttk, scrolledtext, messagebox, filedialog
from tkinter import font as tkfont
from dataclasses import dataclass, field
from typing import Any, Dict, List, Optional, Tuple, Union, Set
import ply.lex as lex
import ply.yacc as yacc
import subprocess
import os
import tempfile
import sys

# ============================================================
# FRONTEND: LÉXICO
# ============================================================

tokens = [
    "ID", "NUMBER", "STRING",
    "EQUALS", "NEQUALS", "LE", "GE",
    "ASSIGN", "LT", "GT",
    "PLUS", "MINUS", "TIMES", "DIVIDE",
    "LPAREN", "RPAREN",
    "LBRACE", "RBRACE",
    "LBRACKET", "RBRACKET",
    "COMMA", "SEMICOLON", "COLON", "DOT",
]

reserved = {
    "if": "IF",
    "else": "ELSE",
    "while": "WHILE",
    "int": "INT",
    "float": "FLOAT",
    "string": "STRING_TYPE",
    "boolean": "BOOLEAN",
    "true": "TRUE",
    "false": "FALSE",
    "print": "PRINT",
}

tokens += list(reserved.values())

t_EQUALS  = r"=="
t_NEQUALS = r"!="
t_LE      = r"<="
t_GE      = r">="
t_ASSIGN  = r"="
t_LT      = r"<"
t_GT      = r">"
t_PLUS    = r"\+"
t_MINUS   = r"-"
t_TIMES   = r"\*"
t_DIVIDE  = r"/"
t_LPAREN  = r"\("
t_RPAREN  = r"\)"
t_LBRACE  = r"\{"
t_RBRACE  = r"\}"
t_LBRACKET = r"\["
t_RBRACKET = r"\]"
t_COMMA    = r","
t_SEMICOLON = r";"
t_COLON    = r":"
t_DOT      = r"\."
t_ignore   = " \t\r"


def t_ID(t):
    r"[a-zA-Z_][a-zA-Z_0-9]*"
    t.type = reserved.get(t.value, "ID")
    return t


def t_NUMBER(t):
    r"\d+(\.\d+)?"
    t.value = float(t.value) if "." in t.value else int(t.value)
    return t


def t_STRING(t):
    r"\"([^\\\n]|(\\.))*?\""
    t.value = t.value[1:-1]
    return t


def t_COMMENT_SINGLE(t):
    r"//[^\n]*"
    pass


def t_COMMENT_MULTI(t):
    r"/\*[\s\S]*?\*/"
    t.lexer.lineno += t.value.count("\n")
    pass


def t_newline(t):
    r"\n+"
    t.lexer.lineno += len(t.value)


def t_error(t):
    t.lexer.errors.append((t.value[0], t.lineno, find_column(t.lexer.lexdata, t)))
    t.lexer.skip(1)


def build_lexer():
    lx = lex.lex()
    lx.errors = []
    return lx


def reset_lexer(lx, code: str):
    lx.lineno = 1
    lx.errors = []
    lx.input(code)


def find_column(text: str, token) -> int:
    last_cr = text.rfind("\n", 0, token.lexpos)
    if last_cr < 0:
        last_cr = -1
    return (token.lexpos - last_cr)


# ============================================================
# FRONTEND: SINTÁCTICO
# ============================================================

precedence = (
    ("left", "PLUS", "MINUS"),
    ("left", "TIMES", "DIVIDE"),
    ("right", "UMINUS"),
)

_last_parse_error: Optional[str] = None


def p_program(p):
    "program : statement_list"
    p[0] = ("PROGRAM", p[1])


def p_statement_list(p):
    """statement_list : statement
                      | statement_list statement"""
    if len(p) == 2:
        p[0] = [p[1]]
    else:
        p[0] = p[1] + [p[2]]


def p_statement(p):
    """statement : expression_statement
                 | declaration_statement
                 | if_statement
                 | while_statement
                 | print_statement
                 | assignment_statement
                 | empty_statement"""
    p[0] = p[1]


def p_expression_statement(p):
    "expression_statement : expression SEMICOLON"
    p[0] = ("EXPR_STMT", p[1], p.lineno(2))


def p_declaration_statement(p):
    """declaration_statement : type ID SEMICOLON
                             | type ID ASSIGN expression SEMICOLON"""
    lineno = p.lineno(2)
    if len(p) == 4:
        p[0] = ("DECLARE", p[1], p[2], None, lineno)
    else:
        p[0] = ("DECLARE", p[1], p[2], p[4], lineno)


def p_type(p):
    """type : INT
            | FLOAT
            | STRING_TYPE
            | BOOLEAN"""
    p[0] = p[1]


def p_if_statement(p):
    """if_statement : IF LPAREN condition RPAREN LBRACE statement_list RBRACE
                    | IF LPAREN condition RPAREN LBRACE statement_list RBRACE ELSE LBRACE statement_list RBRACE"""
    lineno = p.lineno(1)
    if len(p) == 8:
        p[0] = ("IF", p[3], ("BLOCK", p[6], lineno), None, lineno)
    else:
        p[0] = ("IF", p[3], ("BLOCK", p[6], lineno), ("BLOCK", p[10], lineno), lineno)


def p_while_statement(p):
    "while_statement : WHILE LPAREN condition RPAREN LBRACE statement_list RBRACE"
    lineno = p.lineno(1)
    p[0] = ("WHILE", p[3], ("BLOCK", p[6], lineno), lineno)


def p_print_statement(p):
    "print_statement : PRINT LPAREN expression RPAREN SEMICOLON"
    p[0] = ("PRINT", p[3], p.lineno(1))


def p_assignment_statement(p):
    "assignment_statement : ID ASSIGN expression SEMICOLON"
    p[0] = ("ASSIGN", p[1], p[3], p.lineno(1))


def p_condition(p):
    """condition : expression
                 | expression EQUALS expression
                 | expression NEQUALS expression
                 | expression LT expression
                 | expression GT expression
                 | expression LE expression
                 | expression GE expression"""
    if len(p) == 2:
        p[0] = p[1]
    else:
        p[0] = ("COMPARE", p[2], p[1], p[3])


def p_expression(p):
    """expression : term
                  | expression PLUS term
                  | expression MINUS term"""
    if len(p) == 2:
        p[0] = p[1]
    else:
        p[0] = ("BIN_OP", p[2], p[1], p[3])


def p_term(p):
    """term : factor
            | term TIMES factor
            | term DIVIDE factor"""
    if len(p) == 2:
        p[0] = p[1]
    else:
        p[0] = ("BIN_OP", p[2], p[1], p[3])


def p_factor_group(p):
    "factor : LPAREN expression RPAREN"
    p[0] = p[2]


def p_factor_unary(p):
    """factor : PLUS factor
              | MINUS factor %prec UMINUS"""
    p[0] = ("UNARY_OP", p[1], p[2])


def p_factor_atom(p):
    """factor : NUMBER
              | STRING
              | ID
              | TRUE
              | FALSE"""
    tok_type = p.slice[1].type
    lineno = p.lineno(1)
    if tok_type == "NUMBER":
        p[0] = ("NUM", p[1], lineno)
    elif tok_type == "STRING":
        p[0] = ("STR", p[1], lineno)
    elif tok_type == "ID":
        p[0] = ("ID", p[1], lineno)
    elif tok_type == "TRUE":
        p[0] = ("BOOL", True, lineno)
    elif tok_type == "FALSE":
        p[0] = ("BOOL", False, lineno)
    else:
        p[0] = ("UNKNOWN", p[1], lineno)


def p_empty_statement(p):
    "empty_statement : SEMICOLON"
    p[0] = ("EMPTY", p.lineno(1))


def p_error(p):
    global _last_parse_error
    if p:
        _last_parse_error = f"Error de sintaxis en '{p.value}' (línea {p.lineno})"
    else:
        _last_parse_error = "Error de sintaxis al final de la entrada"


def build_parser():
    return yacc.yacc(write_tables=False, debug=False)


def parse_code(parser, lx, code: str):
    global _last_parse_error
    _last_parse_error = None
    reset_lexer(lx, code)
    ast = parser.parse(code, lexer=lx)
    return ast, _last_parse_error, list(lx.errors)


# ============================================================
# TABLA DE SÍMBOLOS
# ============================================================

@dataclass
class SymbolInfo:
    name: str
    type_name: str = "Desconocido"
    value: str = "?"
    decl_line: Optional[int] = None
    refs: int = 0

    @property
    def is_declared(self) -> bool:
        return self.decl_line is not None


TYPE_SIZE = {
    "int": 4,
    "float": 8,
    "boolean": 1,
    "string": 8,
}


def format_value(v: Any) -> str:
    if v is None:
        return "?"
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, str):
        return f"\"{v}\""
    return str(v)


def eval_expr(expr, env: Dict[str, Any]) -> Optional[Any]:
    if expr is None:
        return None
    tag = expr[0]
    if tag == "NUM":
        return expr[1]
    if tag == "STR":
        return expr[1]
    if tag == "BOOL":
        return expr[1]
    if tag == "ID":
        return env.get(expr[1], None)
    if tag == "UNARY_OP":
        op = expr[1]
        v = eval_expr(expr[2], env)
        if v is None:
            return None
        if op == "-":
            try:
                return -v
            except Exception:
                return None
        return v if op == "+" else None
    if tag == "BIN_OP":
        op, left, right = expr[1], expr[2], expr[3]
        a = eval_expr(left, env)
        b = eval_expr(right, env)
        if a is None or b is None:
            return None
        try:
            if op == "+":
                return a + b
            if op == "-":
                return a - b
            if op == "*":
                return a * b
            if op == "/":
                return a / b
        except Exception:
            return None
    if tag == "COMPARE":
        op, left, right = expr[1], expr[2], expr[3]
        a = eval_expr(left, env)
        b = eval_expr(right, env)
        if a is None or b is None:
            return None
        try:
            ops = {"==": lambda x,y: x==y, "!=": lambda x,y: x!=y,
                   "<": lambda x,y: x<y, ">": lambda x,y: x>y,
                   "<=": lambda x,y: x<=y, ">=": lambda x,y: x>=y}
            return ops[op](a, b) if op in ops else None
        except Exception:
            return None
    return None


def walk_ast(node, visit):
    if node is None:
        return
    if isinstance(node, tuple):
        visit(node)
        for child in node[1:]:
            walk_ast(child, visit)
    elif isinstance(node, list):
        for item in node:
            walk_ast(item, visit)


# ============================================================
# PARTE 2 - ANALIZADOR SEMÁNTICO
# ============================================================

@dataclass
class SemanticError:
    message: str
    line: Optional[int] = None
    is_warning: bool = False

    def __str__(self):
        prefix = "ADVERTENCIA" if self.is_warning else "ERROR"
        loc = f" (línea {self.line})" if self.line else ""
        return f"[SEMÁNTICO/{prefix}]{loc}: {self.message}"


class SemanticAnalyzer:
    """
    Realiza comprobación de tipos, declaración y uso de variables,
    y manejo de ámbitos (scope) sobre el AST generado por el parser.
    Produce una lista de SemanticError y anota cada nodo con su tipo
    inferido (guardado en self.node_types).
    """

    def __init__(self):
        self.errors: List[SemanticError] = []
        self.scope_stack: List[Dict[str, str]] = [{}]   # pila de scopes
        self.node_types: Dict[int, str] = {}             # id(node) -> tipo

    # ---- Scope helpers ----

    def _push_scope(self):
        self.scope_stack.append({})

    def _pop_scope(self):
        self.scope_stack.pop()

    def _declare(self, name: str, type_name: str, line: Optional[int]):
        current = self.scope_stack[-1]
        if name in current:
            self.errors.append(SemanticError(
                f"Variable '{name}' ya fue declarada en este ámbito", line))
        else:
            current[name] = type_name

    def _lookup(self, name: str) -> Optional[str]:
        for scope in reversed(self.scope_stack):
            if name in scope:
                return scope[name]
        return None

    def _types_compatible(self, declared: str, assigned: str) -> bool:
        if assigned in ("unknown", "void"):
            return True          # no duplicar el reporte de error
        if declared == assigned:
            return True
        if declared in ("int", "float") and assigned in ("int", "float"):
            return True          # coerción numérica permitida
        return False

    # ---- Análisis principal ----

    def analyze(self, ast) -> bool:
        self.errors = []
        self.scope_stack = [{}]
        self.node_types = {}
        if ast is None:
            self.errors.append(SemanticError("No hay AST disponible para analizar"))
            return False
        self._visit(ast)
        return all(not e.is_warning for e in self.errors)

    def _set_type(self, node, t: str):
        try:
            self.node_types[id(node)] = t
        except Exception:
            pass
        return t

    def _visit(self, node) -> str:
        if node is None:
            return "void"
        if isinstance(node, list):
            for item in node:
                self._visit(item)
            return "void"
        if not isinstance(node, tuple) or not node:
            return "unknown"

        tag = node[0]

        if tag == "PROGRAM":
            _, stmts = node
            for s in stmts:
                self._visit(s)
            return self._set_type(node, "void")

        if tag == "BLOCK":
            _, stmts, line = node
            self._push_scope()
            for s in stmts:
                self._visit(s)
            self._pop_scope()
            return self._set_type(node, "void")

        if tag == "DECLARE":
            _, type_name, name, expr, line = node
            self._declare(name, type_name, line)
            if expr is not None:
                expr_type = self._visit(expr)
                if not self._types_compatible(type_name, expr_type):
                    self.errors.append(SemanticError(
                        f"No se puede asignar tipo '{expr_type}' a '{name}' de tipo '{type_name}'",
                        line))
            return self._set_type(node, "void")

        if tag == "ASSIGN":
            _, name, expr, line = node
            var_type = self._lookup(name)
            if var_type is None:
                self.errors.append(SemanticError(
                    f"Variable '{name}' usada sin ser declarada", line))
                self._visit(expr)
                return self._set_type(node, "void")
            expr_type = self._visit(expr)
            if not self._types_compatible(var_type, expr_type):
                self.errors.append(SemanticError(
                    f"No se puede asignar tipo '{expr_type}' a '{name}' de tipo '{var_type}'",
                    line))
            return self._set_type(node, "void")

        if tag == "PRINT":
            _, expr, line = node
            self._visit(expr)
            return self._set_type(node, "void")

        if tag == "IF":
            _, cond, then_blk, else_blk, line = node
            cond_type = self._visit(cond)
            if cond_type not in ("boolean", "int", "float", "unknown", "void"):
                self.errors.append(SemanticError(
                    f"Condición del 'if' debe ser booleana, se obtuvo '{cond_type}'", line))
            self._visit(then_blk)
            if else_blk is not None:
                self._visit(else_blk)
            return self._set_type(node, "void")

        if tag == "WHILE":
            _, cond, body, line = node
            cond_type = self._visit(cond)
            if cond_type not in ("boolean", "int", "float", "unknown", "void"):
                self.errors.append(SemanticError(
                    f"Condición del 'while' debe ser booleana, se obtuvo '{cond_type}'", line))
            self._visit(body)
            return self._set_type(node, "void")

        if tag == "EXPR_STMT":
            _, expr, line = node
            t = self._visit(expr)
            return self._set_type(node, t)

        if tag == "BIN_OP":
            _, op, left, right = node
            lt = self._visit(left)
            rt = self._visit(right)
            line = self._node_line(left)
            result = self._check_bin_op(op, lt, rt, line, node)
            return self._set_type(node, result)

        if tag == "UNARY_OP":
            _, op, expr = node
            t = self._visit(expr)
            if op == "-" and t not in ("int", "float", "unknown"):
                self.errors.append(SemanticError(
                    f"Operador unario '-' no válido para tipo '{t}'",
                    self._node_line(expr)))
                return self._set_type(node, "unknown")
            return self._set_type(node, t)

        if tag == "COMPARE":
            _, op, left, right = node
            lt = self._visit(left)
            rt = self._visit(right)
            line = self._node_line(left)
            if lt not in ("unknown",) and rt not in ("unknown",):
                if lt != rt and not (lt in ("int","float") and rt in ("int","float")):
                    self.errors.append(SemanticError(
                        f"Comparación '{op}' entre tipos incompatibles '{lt}' y '{rt}'",
                        line))
            return self._set_type(node, "boolean")

        if tag == "ID":
            _, name, line = node
            t = self._lookup(name)
            if t is None:
                self.errors.append(SemanticError(
                    f"Variable '{name}' usada sin ser declarada", line))
                return self._set_type(node, "unknown")
            return self._set_type(node, t)

        if tag == "NUM":
            _, val, line = node
            t = "float" if isinstance(val, float) else "int"
            return self._set_type(node, t)

        if tag == "STR":
            return self._set_type(node, "string")

        if tag == "BOOL":
            return self._set_type(node, "boolean")

        if tag == "EMPTY":
            return self._set_type(node, "void")

        return "unknown"

    def _check_bin_op(self, op: str, lt: str, rt: str, line, node) -> str:
        if lt == "unknown" or rt == "unknown":
            return "unknown"
        if op in ("+", "-", "*", "/"):
            if lt in ("int", "float") and rt in ("int", "float"):
                return "float" if "float" in (lt, rt) else "int"
            if op == "+" and ("string" in (lt, rt)):
                return "string"   # concatenación
            self.errors.append(SemanticError(
                f"Operación '{op}' no válida entre tipos '{lt}' y '{rt}'", line))
            return "unknown"
        return lt if lt == rt else "unknown"

    def _node_line(self, node) -> Optional[int]:
        if isinstance(node, tuple) and len(node) >= 2:
            last = node[-1]
            if isinstance(last, int):
                return last
        return None

    # ---- Resumen ----

    def summary(self) -> str:
        if not self.errors:
            return "✔ Análisis semántico completado sin errores."
        errs  = [e for e in self.errors if not e.is_warning]
        warns = [e for e in self.errors if e.is_warning]
        parts = []
        if errs:
            parts.append(f"{len(errs)} error(es)")
        if warns:
            parts.append(f"{len(warns)} advertencia(s)")
        return "✘ " + ", ".join(parts) + " semánticos encontrados."


# ============================================================
# PARTE 2 - GENERADOR DE CÓDIGO INTERMEDIO (TAC)
# ============================================================

class TACInstruction:
    """Una instrucción de tres direcciones."""
    __slots__ = ("kind", "result", "arg1", "op", "arg2", "label")

    def __init__(self, kind: str, result=None, arg1=None, op=None, arg2=None, label=None):
        self.kind   = kind     # "assign" | "binop" | "unop" | "label" |
                               #  "goto"  | "if_false" | "print" | "param" | "call"
        self.result = result
        self.arg1   = arg1
        self.op     = op
        self.arg2   = arg2
        self.label  = label

    def __str__(self):
        if self.kind == "label":
            return f"{self.label}:"
        if self.kind == "assign":
            return f"    {self.result} = {self.arg1}"
        if self.kind == "binop":
            return f"    {self.result} = {self.arg1} {self.op} {self.arg2}"
        if self.kind == "unop":
            return f"    {self.result} = {self.op}{self.arg1}"
        if self.kind == "goto":
            return f"    goto {self.label}"
        if self.kind == "if_false":
            return f"    if_false {self.arg1} goto {self.label}"
        if self.kind == "print":
            return f"    print {self.arg1}"
        return f"    [TAC:{self.kind}]"


class TACGenerator:
    """
    Recorre el AST anotado y genera código de tres direcciones (TAC).
    Soporta: declaraciones, asignaciones, aritmética, comparaciones,
    if-else y while.
    """

    def __init__(self):
        self.instructions: List[TACInstruction] = []
        self._temp_count = 0
        self._label_count = 0

    # ---- helpers ----

    def _new_temp(self) -> str:
        t = f"t{self._temp_count}"
        self._temp_count += 1
        return t

    def _new_label(self) -> str:
        lbl = f"L{self._label_count}"
        self._label_count += 1
        return lbl

    def _emit(self, instr: TACInstruction):
        self.instructions.append(instr)

    # ---- generación ----

    def generate(self, ast) -> List[TACInstruction]:
        self.instructions = []
        self._temp_count  = 0
        self._label_count = 0
        if ast is not None:
            self._gen(ast)
        return self.instructions

    def _gen(self, node):
        if node is None:
            return
        if isinstance(node, list):
            for item in node:
                self._gen(item)
            return
        if not isinstance(node, tuple) or not node:
            return

        tag = node[0]

        if tag == "PROGRAM":
            _, stmts = node
            for s in stmts:
                self._gen(s)

        elif tag == "BLOCK":
            _, stmts, _ = node
            for s in stmts:
                self._gen(s)

        elif tag == "DECLARE":
            _, _, name, expr, _ = node
            if expr is not None:
                val = self._gen_expr(expr)
                self._emit(TACInstruction("assign", result=name, arg1=val))

        elif tag == "ASSIGN":
            _, name, expr, _ = node
            val = self._gen_expr(expr)
            self._emit(TACInstruction("assign", result=name, arg1=val))

        elif tag == "PRINT":
            _, expr, _ = node
            val = self._gen_expr(expr)
            self._emit(TACInstruction("print", arg1=val))

        elif tag == "IF":
            _, cond, then_blk, else_blk, _ = node
            cond_val = self._gen_expr(cond)
            label_else = self._new_label()
            label_end  = self._new_label()

            self._emit(TACInstruction("if_false", arg1=cond_val, label=label_else))
            self._gen(then_blk)

            if else_blk is not None:
                self._emit(TACInstruction("goto", label=label_end))

            self._emit(TACInstruction("label", label=label_else))

            if else_blk is not None:
                self._gen(else_blk)
                self._emit(TACInstruction("label", label=label_end))

        elif tag == "WHILE":
            _, cond, body, _ = node
            label_start = self._new_label()
            label_end   = self._new_label()

            self._emit(TACInstruction("label", label=label_start))
            cond_val = self._gen_expr(cond)
            self._emit(TACInstruction("if_false", arg1=cond_val, label=label_end))
            self._gen(body)
            self._emit(TACInstruction("goto", label=label_start))
            self._emit(TACInstruction("label", label=label_end))

        elif tag == "EXPR_STMT":
            _, expr, _ = node
            self._gen_expr(expr)

        # EMPTY: nada que emitir

    def _gen_expr(self, node) -> str:
        if node is None:
            return "?"
        if not isinstance(node, tuple) or not node:
            return str(node)

        tag = node[0]

        if tag == "NUM":
            return str(node[1])

        if tag == "STR":
            return f'"{node[1]}"'

        if tag == "BOOL":
            return "true" if node[1] else "false"

        if tag == "ID":
            return node[1]

        if tag == "UNARY_OP":
            _, op, expr = node
            val = self._gen_expr(expr)
            t = self._new_temp()
            self._emit(TACInstruction("unop", result=t, op=op, arg1=val))
            return t

        if tag in ("BIN_OP", "COMPARE"):
            _, op, left, right = node
            lv = self._gen_expr(left)
            rv = self._gen_expr(right)
            t  = self._new_temp()
            self._emit(TACInstruction("binop", result=t, arg1=lv, op=op, arg2=rv))
            return t

        return "?"

    # ---- formato ----

    def format_code(self) -> str:
        if not self.instructions:
            return "; (sin instrucciones)"
        lines = ["; ===== CÓDIGO DE TRES DIRECCIONES (TAC) =====", ""]
        for instr in self.instructions:
            lines.append(str(instr))
        lines.append("")
        lines.append(f"; Total instrucciones: {len(self.instructions)}")
        lines.append(f"; Temporales usados: {self._temp_count}")
        lines.append(f"; Etiquetas usadas: {self._label_count}")
        return "\n".join(lines)


# ============================================================
# PARTE 3 - OPTIMIZADOR DE CÓDIGO INTERMEDIO
# ============================================================

class TACOptimizer:
    """
    Aplica optimizaciones locales al código TAC:
    - Constant Folding   (evaluar expresiones constantes en tiempo de compilación)
    - Constant Propagation (reemplazar variables conocidas por su valor)
    - Eliminación de Código Muerto (temporales nunca usados)
    - Reducción de fuerza (x*1, x+0, x*0, etc.)
    """

    def __init__(self, instructions: List[TACInstruction]):
        self.original  = instructions
        self.optimized: List[TACInstruction] = []
        self.constants: Dict[str, Any] = {}   # var -> valor Python conocido
        self.used_vars: Set[str] = set()

    # ── Helpers de conversión ───────────────────────────────────────────

    def _to_num(self, arg) -> Optional[Any]:
        """Intenta convertir arg a número Python.
        Acepta: int, float, bool, y strings numéricas como '2', '3.14'.
        """
        if isinstance(arg, bool):
            return arg
        if isinstance(arg, (int, float)):
            return arg
        if isinstance(arg, str):
            if arg == "true":
                return True
            if arg == "false":
                return False
            try:
                v = float(arg)
                return int(v) if v == int(v) else v
            except (ValueError, TypeError):
                pass
        return None

    def _resolve(self, arg) -> Optional[Any]:
        """Devuelve el valor constante de arg si se conoce (literal o variable propagada)."""
        num = self._to_num(arg)
        if num is not None:
            return num
        if isinstance(arg, str) and arg in self.constants:
            return self.constants[arg]
        return None

    def _fmt(self, val) -> Any:
        """Formatea un valor constante para almacenarlo en TACInstruction.arg1."""
        if isinstance(val, bool):
            return "true" if val else "false"
        if isinstance(val, float) and val == int(val):
            return int(val)
        return val

    # ── Pase 1: Constant Folding + Propagation ─────────────────────────

    def _constant_folding(self, instrs: List[TACInstruction]) -> List[TACInstruction]:
        result = []
        self.constants.clear()

        OPS = {
            '+':  lambda a, b: a + b,
            '-':  lambda a, b: a - b,
            '*':  lambda a, b: a * b,
            '/':  lambda a, b: int(a / b) if b != 0 else None,
            '==': lambda a, b: a == b,
            '!=': lambda a, b: a != b,
            '<':  lambda a, b: a < b,
            '>':  lambda a, b: a > b,
            '<=': lambda a, b: a <= b,
            '>=': lambda a, b: a >= b,
        }

        for instr in instrs:
            if instr.kind == "assign":
                resolved = self._resolve(instr.arg1)
                if resolved is not None:
                    self.constants[instr.result] = resolved
                    result.append(TACInstruction(
                        "assign", result=instr.result, arg1=self._fmt(resolved)))
                else:
                    result.append(instr)

            elif instr.kind == "binop":
                v1 = self._resolve(instr.arg1)
                v2 = self._resolve(instr.arg2)
                if v1 is not None and v2 is not None and instr.op in OPS:
                    try:
                        folded = OPS[instr.op](v1, v2)
                        if folded is not None:
                            self.constants[instr.result] = folded
                            result.append(TACInstruction(
                                "assign", result=instr.result, arg1=self._fmt(folded)))
                            continue
                    except Exception:
                        pass
                # Propagación parcial: sustituir operandos conocidos
                new = TACInstruction("binop",
                    result=instr.result,
                    arg1=self._fmt(v1) if v1 is not None else instr.arg1,
                    op=instr.op,
                    arg2=self._fmt(v2) if v2 is not None else instr.arg2)
                result.append(new)

            elif instr.kind == "unop":
                v = self._resolve(instr.arg1)
                if v is not None and instr.op == '-':
                    folded = -v
                    self.constants[instr.result] = folded
                    result.append(TACInstruction(
                        "assign", result=instr.result, arg1=self._fmt(folded)))
                else:
                    result.append(instr)

            else:
                result.append(instr)

        return result

    # ── Pase 2: Eliminación de Código Muerto ───────────────────────────

    def _dead_code_elimination(self, instrs: List[TACInstruction]) -> List[TACInstruction]:
        self.used_vars.clear()

        # Colectar todas las variables/temps que realmente se leen
        for instr in instrs:
            for arg in (instr.arg1, instr.arg2):
                if isinstance(arg, str) and not arg.startswith('"'):
                    if self._to_num(arg) is None:   # no es literal numérico
                        self.used_vars.add(arg)

        result = []
        for instr in instrs:
            if instr.kind in ("assign", "binop", "unop") and instr.result:
                r = instr.result
                # Eliminar solo temporales no usados
                if r.startswith('t') and r[1:].isdigit() and r not in self.used_vars:
                    continue
            result.append(instr)

        return result

    # ── Pase 3: Reducción de fuerza ────────────────────────────────────

    def _strength_reduction(self, instrs: List[TACInstruction]) -> List[TACInstruction]:
        result = []
        for instr in instrs:
            if instr.kind == "binop":
                a1, op, a2 = instr.arg1, instr.op, instr.arg2
                v1, v2 = self._to_num(a1), self._to_num(a2)

                # x * 0  o  0 * x  →  0
                if op == '*' and (v1 == 0 or v2 == 0):
                    result.append(TACInstruction("assign", result=instr.result, arg1=0))
                    self.constants[instr.result] = 0
                    continue
                # x * 1  o  1 * x  →  x
                if op == '*' and v2 == 1:
                    result.append(TACInstruction("assign", result=instr.result, arg1=a1))
                    continue
                if op == '*' and v1 == 1:
                    result.append(TACInstruction("assign", result=instr.result, arg1=a2))
                    continue
                # x + 0  o  0 + x  →  x
                if op == '+' and v2 == 0:
                    result.append(TACInstruction("assign", result=instr.result, arg1=a1))
                    continue
                if op == '+' and v1 == 0:
                    result.append(TACInstruction("assign", result=instr.result, arg1=a2))
                    continue
                # x - 0  →  x
                if op == '-' and v2 == 0:
                    result.append(TACInstruction("assign", result=instr.result, arg1=a1))
                    continue

            result.append(instr)
        return result

    # ── Pipeline principal ──────────────────────────────────────────────

    def optimize(self) -> List[TACInstruction]:
        instrs = self._constant_folding(self.original)
        instrs = self._dead_code_elimination(instrs)
        instrs = self._strength_reduction(instrs)
        # Segunda pasada de folding para capturar lo que liberó la DCE
        instrs = self._constant_folding(instrs)
        instrs = self._dead_code_elimination(instrs)
        self.optimized = instrs
        return instrs

    def format_code(self) -> str:
        if not self.optimized:
            return "; (sin instrucciones optimizadas)"
        orig = len(self.original)
        opt  = len(self.optimized)
        pct  = round((orig - opt) / orig * 100) if orig else 0
        lines = ["; ===== CÓDIGO OPTIMIZADO (TAC) =====",
                 f"; Aplicadas: Constant Folding, Propagation, Dead Code Elimination, Strength Reduction",
                 ""]
        for instr in self.optimized:
            lines.append(str(instr))
        lines += [
            "",
            f"; Instrucciones originales : {orig}",
            f"; Instrucciones optimizadas: {opt}",
            f"; Reducción                : {orig - opt} instrucciones ({pct}% menos)",
        ]
        return "\n".join(lines)


# ============================================================
# PARTE 3 - GENERADOR DE CÓDIGO ENSAMBLADOR (NASM x86)
# ============================================================

class ASMGenerator:
    """
    Genera código ensamblador NASM x86 (32 bits) a partir de TAC optimizado.
    """
    
    def __init__(self, tac_instructions: List[TACInstruction]):
        self.tac = tac_instructions
        self.asm_lines: List[str] = []
        self.var_locations: Dict[str, str] = {}     # var -> nombre de etiqueta de memoria
        self.string_literals: Dict[str, str] = {}   # contenido -> etiqueta
        self.str_counter = 0
        self.label_counter = 0
        self.current_label = None
        
    def generate(self) -> str:
        """Genera el código ensamblador completo."""
        self.asm_lines = []
        self._collect_strings()
        self._emit_header()
        self._emit_data_section()
        self._emit_bss_section()
        self._emit_text_section()
        return "\n".join(self.asm_lines)
    
    def _is_numeric_string(self, s) -> bool:
        """Retorna True si la cadena representa un número (entero o flotante)."""
        if not isinstance(s, str):
            return False
        try:
            float(s)
            return True
        except (ValueError, TypeError):
            return False

    def _sanitize_label(self, name: str) -> str:
        """Convierte un nombre a una etiqueta NASM válida (sin puntos ni caracteres raros)."""
        result = ""
        for ch in name:
            if ch.isalnum() or ch == '_':
                result += ch
            else:
                result += '_'
        # Si empieza con dígito, agregar prefijo
        if result and result[0].isdigit():
            result = "v_" + result
        return result

    def _register_var(self, name: str):
        """Registra una variable/temporal en var_locations si no existe ya."""
        if name in self.var_locations:
            return
        safe = self._sanitize_label(name)
        if name.startswith('t') and len(name) > 1 and name[1:].isdigit():
            self.var_locations[name] = f"temp_{name[1:]}"
        else:
            self.var_locations[name] = f"var_{safe}"

    def _collect_strings(self):
        """Recolecta literales de cadena Y pre-declara TODAS las variables y temporales."""
        for instr in self.tac:
            # --- Literales de cadena ---
            if instr.kind == "print":
                arg = instr.arg1
                if isinstance(arg, str) and arg.startswith('"'):
                    content = arg[1:-1]
                    if content not in self.string_literals:
                        lbl = f"str_{self.str_counter}"
                        self.string_literals[content] = lbl
                        self.str_counter += 1
            elif instr.kind == "assign":
                if isinstance(instr.arg1, str) and instr.arg1.startswith('"'):
                    content = instr.arg1[1:-1]
                    if content not in self.string_literals:
                        lbl = f"str_{self.str_counter}"
                        self.string_literals[content] = lbl
                        self.str_counter += 1

            # --- Registrar resultado de instrucciones ---
            if instr.kind in ("assign", "binop", "unop"):
                if instr.result:
                    self._register_var(instr.result)

            # --- Registrar operandos que sean variables/temporales ---
            for arg in (instr.arg1, instr.arg2):
                if isinstance(arg, str) and not arg.startswith('"'):
                    if arg in ('true', 'false'):
                        continue
                    if self._is_numeric_string(arg):
                        continue
                    self._register_var(arg)
                        
    def _new_label(self) -> str:
        lbl = f".L{self.label_counter}"
        self.label_counter += 1
        return lbl
    
    def _emit_header(self):
        self.asm_lines.extend([
            "; =========================================",
            "; Código generado por el compilador",
            "; Arquitectura: x86 (32 bits) NASM",
            "; =========================================",
            "",
            "section .data",
            "    fmt_int     db  \"%d\", 10, 0",
            "    fmt_float   db  \"%f\", 10, 0",
            "    fmt_str     db  \"%s\", 10, 0",
            "    fmt_bool    db  \"%s\", 10, 0",
            "    str_true    db  \"true\", 0",
            "    str_false   db  \"false\", 0",
            ""
        ])
        
    def _emit_data_section(self):
        """Emitir literales de cadena en .data."""
        if not self.string_literals:
            return
        self.asm_lines.append("    ; Literales de cadena")
        for content, lbl in self.string_literals.items():
            # Escapar caracteres especiales
            escaped = content.replace('\\', '\\\\').replace('"', '\\"')
            self.asm_lines.append(f"    {lbl} db \"{escaped}\", 0")
        self.asm_lines.append("")
        
    def _emit_bss_section(self):
        """Variables no inicializadas."""
        if not self.var_locations:
            return
        self.asm_lines.append("section .bss")
        for var, lbl in self.var_locations.items():
            self.asm_lines.append(f"    {lbl} resd 1")
        self.asm_lines.append("")
        
    def _emit_text_section(self):
        self.asm_lines.extend([
            "section .text",
            "    global _main",
            "    extern _printf",
            "    extern _exit",
            "",
            "_main:",
            "    push ebp",
            "    mov ebp, esp",
            ""
        ])
        
        # Mapa de etiquetas TAC a etiquetas ASM
        tac_label_to_asm = {}
        
        # Primera pasada: recolectar etiquetas
        for instr in self.tac:
            if instr.kind == "label":
                tac_label_to_asm[instr.label] = self._new_label()
                
        # Segunda pasada: emitir código
        for instr in self.tac:
            if instr.kind == "label":
                self.asm_lines.append(f"{tac_label_to_asm[instr.label]}:")
            elif instr.kind == "assign":
                self._emit_assign(instr)
            elif instr.kind == "binop":
                self._emit_binop(instr)
            elif instr.kind == "unop":
                self._emit_unop(instr)
            elif instr.kind == "print":
                self._emit_print(instr)
            elif instr.kind == "goto":
                self.asm_lines.append(f"    jmp {tac_label_to_asm[instr.label]}")
            elif instr.kind == "if_false":
                self._emit_if_false(instr, tac_label_to_asm)
                
        # Epílogo
        self.asm_lines.extend([
            "",
            "    ; Salida del programa",
            "    xor eax, eax",
            "    leave",
            "    ret",
            ""
        ])
        
    def _emit_assign(self, instr: TACInstruction):
        dest = self._get_location(instr.result)
        src = self._get_operand(instr.arg1)
        self.asm_lines.extend([
            f"    ; {instr}",
            f"    mov eax, {src}",
            f"    mov [{dest}], eax"
        ])
        
    def _emit_binop(self, instr: TACInstruction):
        dest = self._get_location(instr.result)
        left = self._get_operand(instr.arg1)
        right = self._get_operand(instr.arg2)
        self.asm_lines.append(f"    ; {instr}")
        # Cargar left en eax
        self.asm_lines.append(f"    mov eax, {left}")
        if instr.op in ('+', '-', '*', '/'):
            if instr.op == '+':
                self.asm_lines.append(f"    add eax, {right}")
            elif instr.op == '-':
                self.asm_lines.append(f"    sub eax, {right}")
            elif instr.op == '*':
                self.asm_lines.extend([
                    f"    mov ebx, {right}",
                    "    imul ebx"
                ])
            elif instr.op == '/':
                self.asm_lines.extend([
                    "    cdq",
                    f"    mov ebx, {right}",
                    "    idiv ebx"
                ])
            self.asm_lines.append(f"    mov [{dest}], eax")
        elif instr.op in ('==', '!=', '<', '>', '<=', '>='):
            # Etiquetas únicas para cada comparación
            lbl_true = self._new_label()
            lbl_end  = self._new_label()
            self.asm_lines.extend([
                f"    cmp eax, {right}",
            ])
            if instr.op == '==':
                self.asm_lines.append(f"    je {lbl_true}")
            elif instr.op == '!=':
                self.asm_lines.append(f"    jne {lbl_true}")
            elif instr.op == '<':
                self.asm_lines.append(f"    jl {lbl_true}")
            elif instr.op == '>':
                self.asm_lines.append(f"    jg {lbl_true}")
            elif instr.op == '<=':
                self.asm_lines.append(f"    jle {lbl_true}")
            elif instr.op == '>=':
                self.asm_lines.append(f"    jge {lbl_true}")
            self.asm_lines.extend([
                "    xor eax, eax",
                f"    jmp {lbl_end}",
                f"{lbl_true}:",
                "    mov eax, 1",
                f"{lbl_end}:",
                f"    mov [{dest}], eax"
            ])
            
    def _emit_unop(self, instr: TACInstruction):
        dest = self._get_location(instr.result)
        src = self._get_operand(instr.arg1)
        self.asm_lines.append(f"    ; {instr}")
        if instr.op == '-':
            self.asm_lines.extend([
                f"    mov eax, {src}",
                "    neg eax",
                f"    mov [{dest}], eax"
            ])
        else:
            self.asm_lines.extend([
                f"    mov eax, {src}",
                f"    mov [{dest}], eax"
            ])
            
    def _emit_print(self, instr: TACInstruction):
        arg = instr.arg1
        self.asm_lines.append(f"    ; print {arg}")
        if isinstance(arg, str) and arg.startswith('"'):
            # Literal de cadena
            content = arg[1:-1]
            lbl = self.string_literals[content]
            self.asm_lines.extend([
                f"    push {lbl}",
                "    push fmt_str",
                "    call _printf",
                "    add esp, 8"
            ])
        else:
            # Variable o temporal
            val = self._get_operand(arg)
            # Determinar si es booleano, entero, etc.
            # Simplificación: siempre usamos fmt_int o fmt_str según el valor
            if isinstance(arg, str) and arg in ('true', 'false'):
                bool_lbl = "str_true" if arg == 'true' else "str_false"
                self.asm_lines.extend([
                    f"    push {bool_lbl}",
                    "    push fmt_bool",
                    "    call _printf",
                    "    add esp, 8"
                ])
            else:
                self.asm_lines.extend([
                    f"    push dword [{val}]",
                    "    push fmt_int",
                    "    call _printf",
                    "    add esp, 8"
                ])
                
    def _emit_if_false(self, instr: TACInstruction, label_map: Dict[str, str]):
        arg = instr.arg1
        self.asm_lines.append(f"    ; if_false {arg} goto {instr.label}")
        # Si es un valor inmediato, cargar directamente; si es variable, desreferenciar
        if isinstance(arg, (int, float, bool)) or self._is_numeric_string(str(arg) if arg else ""):
            val = self._get_operand(arg)
            self.asm_lines.append(f"    mov eax, {val}")
        else:
            cond = self._get_operand(arg)
            self.asm_lines.append(f"    mov eax, [{cond}]")
        self.asm_lines.extend([
            "    cmp eax, 0",
            f"    je {label_map[instr.label]}"
        ])
        
    def _get_operand(self, arg) -> str:
        """Convierte un operando TAC a operando ASM."""
        if arg is None:
            return "0"
        # bool debe ir ANTES de int/float porque bool es subclase de int en Python
        if isinstance(arg, bool):
            return "1" if arg else "0"
        if isinstance(arg, (int, float)):
            # Convertir float a entero para instrucciones de enteros x86
            return str(int(arg))
        if isinstance(arg, str):
            if arg.startswith('"'):
                return "0"
            if arg == 'true':
                return "1"
            if arg == 'false':
                return "0"
            # Si la cadena representa un número, devolver el valor inmediato
            if self._is_numeric_string(arg):
                try:
                    return str(int(float(arg)))
                except Exception:
                    return "0"
            # Es una variable o temporal
            self._register_var(arg)
            return self.var_locations[arg]
        return str(arg)
    
    def _get_location(self, var: str) -> str:
        if var not in self.var_locations:
            self._register_var(var)
        return self.var_locations[var]


# ============================================================
# FUNCIONES PARA COMPILAR A EXE
# ============================================================

def check_nasm_gcc() -> Tuple[bool, str]:
    """Verifica si NASM y GCC están disponibles."""
    try:
        subprocess.run(["nasm", "-v"], capture_output=True, check=True)
    except (subprocess.SubprocessError, FileNotFoundError):
        return False, "NASM no está instalado o no está en el PATH."
    try:
        subprocess.run(["gcc", "--version"], capture_output=True, check=True)
    except (subprocess.SubprocessError, FileNotFoundError):
        return False, "GCC (MinGW) no está instalado o no está en el PATH."
    return True, ""

def compile_asm_to_exe(asm_code: str, exe_path: str = "programa.exe") -> Tuple[bool, str]:
    """
    Toma el código ensamblador, lo guarda en un archivo temporal,
    lo ensambla con NASM y enlaza con GCC para producir un ejecutable.
    Retorna (éxito, mensaje).
    """
    # Verificar herramientas
    ok, msg = check_nasm_gcc()
    if not ok:
        return False, msg
    
    # Crear archivos temporales
    with tempfile.NamedTemporaryFile(mode='w', suffix='.asm', delete=False, encoding='utf-8') as f:
        asm_file = f.name
        f.write(asm_code)
    
    obj_file = asm_file.replace('.asm', '.obj')
    exe_file = exe_path if exe_path.endswith('.exe') else exe_path + '.exe'
    
    try:
        # Ensamblar con NASM (formato win32)
        nasm_cmd = ["nasm", "-f", "win32", asm_file, "-o", obj_file]
        result = subprocess.run(nasm_cmd, capture_output=True, text=True)
        if result.returncode != 0:
            return False, f"Error de NASM:\n{result.stderr}"
        
        # Enlazar con GCC
        gcc_cmd = ["gcc", obj_file, "-o", exe_file, "-m32"]
        result = subprocess.run(gcc_cmd, capture_output=True, text=True)
        if result.returncode != 0:
            return False, f"Error de GCC:\n{result.stderr}"
        
        return True, exe_file
    except Exception as e:
        return False, f"Excepción: {str(e)}"
    finally:
        # Limpiar archivos temporales
        try:
            os.unlink(asm_file)
        except:
            pass
        try:
            os.unlink(obj_file)
        except:
            pass

def run_exe(exe_path: str):
    """Ejecuta el .exe en una nueva ventana de consola que permanece abierta."""
    if sys.platform == "win32":
        folder = os.path.dirname(os.path.abspath(exe_path))
        name   = os.path.basename(exe_path)
        cmd = (
            f'start cmd /k "cd /d "{folder}" && '
            f'echo ============================================ && '
            f'echo    Compiladores - Proyecto Final && '
            f'echo ============================================ && '
            f'echo. && '
            f'"{name}" && '
            f'echo. && '
            f'echo ---- Ejecucion terminada. Cierra esta ventana cuando quieras. && '
            f'echo ============================================"'
        )
        os.system(cmd)
    else:
        os.system(f'x-terminal-emulator -e "{exe_path}; read"')


# ============================================================
# GUI PRINCIPAL
# ============================================================

class AnalyzerApp:
    def __init__(self, root: tk.Tk):
        self.root = root
        self.root.title("Compiladores Proyecto Final")
        self.root.geometry("1300x860")
        self.root.minsize(1000, 680)

        self.default_font = tkfont.Font(family="Consolas", size=10)
        self.tree_font    = tkfont.Font(family="Arial", size=9, weight="bold")

        self.lexer  = build_lexer()
        self.parser = build_parser()

        self.ast:     Optional[tuple] = None
        self.symbols: Dict[str, SymbolInfo] = {}
        self.current_step = 0

        # Parte 2
        self.semantic_analyzer = SemanticAnalyzer()
        self.tac_generator     = TACGenerator()
        self.tac_instructions: List[TACInstruction] = []
        self.semantic_ok: bool = False

        # Parte 3
        self.tac_optimizer: Optional[TACOptimizer] = None
        self.optimized_tac: List[TACInstruction] = []
        self.asm_generator: Optional[ASMGenerator] = None
        self.asm_code: str = ""

        self._build_styles()
        self._build_ui()
        self._bind_shortcuts()
        self._load_example_code()

    def _build_styles(self):
        style = ttk.Style()
        try:
            style.theme_use("clam")
        except Exception:
            pass
        style.configure("Title.TLabel",   font=("Arial", 15, "bold"))
        style.configure("Section.TLabel", font=("Arial", 11, "bold"))
        style.configure("OK.TLabel",      font=("Arial", 10), foreground="#1a7a1a")
        style.configure("ERR.TLabel",     font=("Arial", 10), foreground="#b30000")

    def _build_ui(self):
        main = ttk.Frame(self.root, padding=10)
        main.grid(row=0, column=0, sticky="nsew")
        self.root.columnconfigure(0, weight=1)
        self.root.rowconfigure(0, weight=1)

        ttk.Label(
            main,
            text="PROYECTO - COMPILADOR  |  Partes I, II y III",
            style="Title.TLabel"
        ).grid(row=0, column=0, sticky="w", pady=(0, 8))

        self.notebook = ttk.Notebook(main)
        self.notebook.grid(row=1, column=0, sticky="nsew")
        main.rowconfigure(1, weight=1)
        main.columnconfigure(0, weight=1)

        # Tabs
        self.info_tab     = ttk.Frame(self.notebook)
        self.editor_tab   = ttk.Frame(self.notebook)
        self.lex_tab      = ttk.Frame(self.notebook)
        self.tree_tab     = ttk.Frame(self.notebook)
        self.sym_tab      = ttk.Frame(self.notebook)
        self.sem_tab      = ttk.Frame(self.notebook)
        self.tac_tab      = ttk.Frame(self.notebook)
        self.opt_tab      = ttk.Frame(self.notebook)   # NUEVO: Optimización
        self.asm_tab      = ttk.Frame(self.notebook)   # NUEVO: Ensamblador
        self.exe_tab      = ttk.Frame(self.notebook)   # NUEVO: Ejecutable
        self.log_tab      = ttk.Frame(self.notebook)

        self.notebook.add(self.info_tab,   text="① Información")
        self.notebook.add(self.editor_tab, text="② Editor")
        self.notebook.add(self.lex_tab,    text="③ Léxico")
        self.notebook.add(self.tree_tab,   text="④ Árbol Sintáctico")
        self.notebook.add(self.sym_tab,    text="⑤ Tabla Símbolos")
        self.notebook.add(self.sem_tab,    text="⑥ Anál. Semántico")
        self.notebook.add(self.tac_tab,    text="⑦ Cód. Intermedio")
        self.notebook.add(self.opt_tab,    text="⑧ Optimizado")
        self.notebook.add(self.asm_tab,    text="⑨ Ensamblador")
        self.notebook.add(self.exe_tab,    text="⑩ Ejecutable")
        self.notebook.add(self.log_tab,    text="⑪ Errores / Log")

        self._setup_info_tab(self.info_tab)
        self._setup_editor_tab(self.editor_tab)
        self._setup_lex_tab(self.lex_tab)
        self._setup_tree_tab(self.tree_tab)
        self._setup_sym_tab(self.sym_tab)
        self._setup_sem_tab(self.sem_tab)
        self._setup_tac_tab(self.tac_tab)
        self._setup_opt_tab(self.opt_tab)      # nuevo
        self._setup_asm_tab(self.asm_tab)      # nuevo
        self._setup_exe_tab(self.exe_tab)      # nuevo
        self._setup_log_tab(self.log_tab)

        # ---- Barra inferior ----
        bottom = ttk.Frame(main)
        bottom.grid(row=2, column=0, sticky="ew", pady=(8, 0))
        bottom.columnconfigure(9, weight=1)

        self.btn_next = ttk.Button(bottom, text="Siguiente Paso ▶", command=self.next_step)
        self.btn_next.grid(row=0, column=0, padx=4)

        ttk.Button(bottom, text="Léxico (Ctrl+L)",    command=self.analyze_lexical).grid(row=0, column=1, padx=3)
        ttk.Button(bottom, text="Sintaxis (Ctrl+P)",  command=self.analyze_syntax).grid(row=0, column=2, padx=3)
        ttk.Button(bottom, text="Símbolos (Ctrl+T)",  command=self.show_symbol_table).grid(row=0, column=3, padx=3)
        ttk.Button(bottom, text="Semántico (Ctrl+S)", command=self.analyze_semantic).grid(row=0, column=4, padx=3)
        ttk.Button(bottom, text="Cód. Int. (Ctrl+I)", command=self.generate_tac).grid(row=0, column=5, padx=3)
        ttk.Button(bottom, text="Optimizar (Ctrl+O)", command=self.optimize_tac).grid(row=0, column=6, padx=3)
        ttk.Button(bottom, text="Ensamblador (Ctrl+A)", command=self.generate_assembly).grid(row=0, column=7, padx=3)
        ttk.Button(bottom, text="Limpiar (Ctrl+K)",   command=self.clear_all).grid(row=0, column=8, padx=3)

        self.status = ttk.Label(bottom, text="Listo.", anchor="w")
        self.status.grid(row=0, column=9, sticky="ew", padx=(10, 0))

    def _setup_info_tab(self, parent):
        box = ttk.Frame(parent, padding=10)
        box.pack(fill="both", expand=True)
        info = (
            "COMPILADORES — PROYECTO FINAL\n"
            "Ingeniería en Sistemas\n\n"
            "CARACTERÍSTICAS DEL LENGUAJE:\n"
            "  • Tipos: int, float, string, boolean\n"
            "  • Control: if-else, while\n"
            "  • Operadores: +, -, *, /, =, ==, !=, <, >, <=, >=\n"
            "  • print(expr);\n"
            "  • Comentarios: // y /* */\n\n"
            "FLUJO DE COMPILACIÓN:\n"
            "  ② Editor          — Ingresar código fuente\n"
            "  ③ Léxico          — Tokens generados\n"
            "  ④ Árbol Sintáctico — AST gráfico\n"
            "  ⑤ Tabla Símbolos  — Variables declaradas\n"
            "  ⑥ Anál. Semántico — Errores semánticos + árbol anotado\n"
            "  ⑦ Cód. Intermedio — Código de tres direcciones (TAC)\n"
            "  ⑧ Optimizado      — TAC después de optimizaciones\n"
            "  ⑨ Ensamblador     — Código NASM x86 generado\n"
            "  ⑩ Ejecutable      — Compilar y ejecutar .EXE\n\n"
            "ATAJOS DE TECLADO:\n"
            "  Ctrl+L  Análisis léxico\n"
            "  Ctrl+P  Análisis sintáctico\n"
            "  Ctrl+T  Tabla de símbolos\n"
            "  Ctrl+S  Análisis semántico\n"
            "  Ctrl+I  Código intermedio\n"
            "  Ctrl+O  Optimizar TAC\n"
            "  Ctrl+A  Generar ensamblador\n"
            "  Ctrl+K  Limpiar todo\n\n"
            "Guía para empezar:\n"
            "  1. Clic en el botón 'Siguiente Paso ▶' repetidamente\n"
            "  2. O usa el ejemplo 'Completo' para ver el factorial\n"
            "  3. Sigue hasta la pestaña ⑩ y presiona 'Compilar a .EXE'\n"
        )
        txt = scrolledtext.ScrolledText(box, wrap=tk.WORD, font=("Arial", 10))
        txt.pack(fill="both", expand=True)
        txt.insert("1.0", info)
        txt.configure(state="disabled")

    def _setup_editor_tab(self, parent):
        outer = ttk.Frame(parent, padding=8)
        outer.pack(fill="both", expand=True)
        outer.rowconfigure(1, weight=1)
        outer.columnconfigure(0, weight=1)

        ttk.Label(outer, text="EDITOR DE CÓDIGO — Ingrese su programa:", style="Section.TLabel").grid(
            row=0, column=0, sticky="w", pady=(0, 6))

        ef = ttk.Frame(outer)
        ef.grid(row=1, column=0, sticky="nsew")
        ef.rowconfigure(0, weight=1)
        ef.columnconfigure(0, weight=1)

        self.code_editor = tk.Text(ef, wrap="none", font=self.default_font, undo=True)
        ysb = ttk.Scrollbar(ef, orient="vertical",   command=self.code_editor.yview)
        xsb = ttk.Scrollbar(ef, orient="horizontal", command=self.code_editor.xview)
        self.code_editor.configure(yscrollcommand=ysb.set, xscrollcommand=xsb.set)
        self.code_editor.grid(row=0, column=0, sticky="nsew")
        ysb.grid(row=0, column=1, sticky="ns")
        xsb.grid(row=1, column=0, sticky="ew")

        btns = ttk.Frame(outer)
        btns.grid(row=2, column=0, sticky="ew", pady=(8, 0))
        ttk.Button(btns, text="Abrir…",   command=self.open_file).pack(side="left", padx=3)
        ttk.Button(btns, text="Guardar…", command=self.save_file).pack(side="left", padx=3)
        ttk.Label(btns, text="Ejemplos:").pack(side="left", padx=(15, 6))
        ttk.Button(btns, text="Asignación", command=self._load_simple_assignment).pack(side="left", padx=2)
        ttk.Button(btns, text="Aritmética", command=self._load_arithmetic_example).pack(side="left", padx=2)
        ttk.Button(btns, text="Control",    command=self._load_control_example).pack(side="left", padx=2)
        ttk.Button(btns, text="Completo",   command=self._load_complete_example).pack(side="left", padx=2)
        ttk.Button(btns, text="Con errores semánticos", command=self._load_semantic_error_example).pack(side="left", padx=2)

    def _setup_lex_tab(self, parent):
        outer = ttk.Frame(parent, padding=8)
        outer.pack(fill="both", expand=True)
        outer.rowconfigure(1, weight=1)
        outer.columnconfigure(0, weight=1)

        ttk.Label(outer, text="ANÁLISIS LÉXICO — Tokens identificados:", style="Section.TLabel").grid(
            row=0, column=0, sticky="w", pady=(0, 6))

        cols = ("#", "Tipo", "Lexema", "Valor", "Línea", "Col")
        self.token_tree = ttk.Treeview(outer, columns=cols, show="headings")
        for col in cols:
            self.token_tree.heading(col, text=col)
            self.token_tree.column(col, width=110, anchor="center", stretch=True)
        self.token_tree.column("Lexema", width=220, anchor="w")
        self.token_tree.column("Valor",  width=160, anchor="w")

        ysb = ttk.Scrollbar(outer, orient="vertical",   command=self.token_tree.yview)
        xsb = ttk.Scrollbar(outer, orient="horizontal", command=self.token_tree.xview)
        self.token_tree.configure(yscrollcommand=ysb.set, xscrollcommand=xsb.set)
        self.token_tree.grid(row=1, column=0, sticky="nsew")
        ysb.grid(row=1, column=1, sticky="ns")
        xsb.grid(row=2, column=0, sticky="ew")

        info = ttk.Frame(outer)
        info.grid(row=3, column=0, sticky="ew", pady=(6, 0))
        self.token_count_label = ttk.Label(info, text="Total de tokens: 0")
        self.token_count_label.pack(side="left", padx=(0, 20))
        self.lex_status_label = ttk.Label(info, text="Estado: No analizado")
        self.lex_status_label.pack(side="left")

    def _setup_tree_tab(self, parent):
        outer = ttk.Frame(parent, padding=8)
        outer.pack(fill="both", expand=True)
        outer.rowconfigure(1, weight=1)
        outer.columnconfigure(0, weight=1)

        ttk.Label(outer, text="ÁRBOL SINTÁCTICO — Vista gráfica:", style="Section.TLabel").grid(
            row=0, column=0, sticky="w", pady=(0, 6))

        cf = ttk.Frame(outer)
        cf.grid(row=1, column=0, sticky="nsew")
        cf.rowconfigure(0, weight=1)
        cf.columnconfigure(0, weight=1)

        self.tree_canvas = tk.Canvas(cf, bg="white")
        v = ttk.Scrollbar(cf, orient="vertical",   command=self.tree_canvas.yview)
        h = ttk.Scrollbar(cf, orient="horizontal", command=self.tree_canvas.xview)
        self.tree_canvas.configure(yscrollcommand=v.set, xscrollcommand=h.set)
        self.tree_canvas.grid(row=0, column=0, sticky="nsew")
        v.grid(row=0, column=1, sticky="ns")
        h.grid(row=1, column=0, sticky="ew")

        info = ttk.Frame(outer)
        info.grid(row=2, column=0, sticky="ew", pady=(6, 0))
        self.syn_status_label = ttk.Label(info, text="Estado: No analizado")
        self.syn_status_label.pack(side="left")

        zoom_box = ttk.Frame(info)
        zoom_box.pack(side="right")
        ttk.Button(zoom_box, text="Zoom -",  command=lambda: self._zoom_tree(0.9)).pack(side="left", padx=2)
        ttk.Button(zoom_box, text="Zoom +",  command=lambda: self._zoom_tree(1.1)).pack(side="left", padx=2)
        ttk.Button(zoom_box, text="Centrar", command=self._center_tree).pack(side="left", padx=2)

        self._tree_scale = 1.0

    def _setup_sym_tab(self, parent):
        outer = ttk.Frame(parent, padding=8)
        outer.pack(fill="both", expand=True)
        outer.rowconfigure(1, weight=1)
        outer.columnconfigure(0, weight=1)

        ttk.Label(outer, text="TABLA DE SÍMBOLOS — Identificadores:", style="Section.TLabel").grid(
            row=0, column=0, sticky="w", pady=(0, 6))

        cols = ("#", "Nombre", "Declarado", "Tipo", "Valor", "Línea decl", "Refs", "Dirección")
        self.sym_tree = ttk.Treeview(outer, columns=cols, show="headings")
        for col in cols:
            self.sym_tree.heading(col, text=col)
            self.sym_tree.column(col, width=120, anchor="center", stretch=True)
        self.sym_tree.column("Nombre", width=180, anchor="w")
        self.sym_tree.column("Valor",  width=240, anchor="w")

        ysb = ttk.Scrollbar(outer, orient="vertical",   command=self.sym_tree.yview)
        xsb = ttk.Scrollbar(outer, orient="horizontal", command=self.sym_tree.xview)
        self.sym_tree.configure(yscrollcommand=ysb.set, xscrollcommand=xsb.set)
        self.sym_tree.grid(row=1, column=0, sticky="nsew")
        ysb.grid(row=1, column=1, sticky="ns")
        xsb.grid(row=2, column=0, sticky="ew")

        info = ttk.Frame(outer)
        info.grid(row=3, column=0, sticky="ew", pady=(6, 0))
        self.sym_count_label = ttk.Label(info, text="Total de símbolos: 0")
        self.sym_count_label.pack(side="left")

    def _setup_sem_tab(self, parent):
        outer = ttk.Frame(parent, padding=8)
        outer.pack(fill="both", expand=True)
        outer.rowconfigure(2, weight=1)
        outer.columnconfigure(0, weight=1)

        ttk.Label(outer, text="ANALIZADOR SEMÁNTICO — Errores y árbol anotado:",
                  style="Section.TLabel").grid(row=0, column=0, sticky="w", pady=(0, 4))

        err_frame = ttk.LabelFrame(outer, text="Errores / Advertencias Semánticas", padding=6)
        err_frame.grid(row=1, column=0, sticky="ew", pady=(0, 6))
        err_frame.columnconfigure(0, weight=1)

        self.sem_errors_box = scrolledtext.ScrolledText(
            err_frame, wrap="word", font=("Consolas", 10), height=7,
            bg="#fff8f8", foreground="#8b0000")
        self.sem_errors_box.pack(fill="both", expand=True)
        self.sem_errors_box.configure(state="disabled")

        tree_frame = ttk.LabelFrame(outer, text="Árbol Semántico Anotado (con tipos)", padding=4)
        tree_frame.grid(row=2, column=0, sticky="nsew")
        tree_frame.rowconfigure(0, weight=1)
        tree_frame.columnconfigure(0, weight=1)

        self.sem_canvas = tk.Canvas(tree_frame, bg="white")
        sv = ttk.Scrollbar(tree_frame, orient="vertical",   command=self.sem_canvas.yview)
        sh = ttk.Scrollbar(tree_frame, orient="horizontal", command=self.sem_canvas.xview)
        self.sem_canvas.configure(yscrollcommand=sv.set, xscrollcommand=sh.set)
        self.sem_canvas.grid(row=0, column=0, sticky="nsew")
        sv.grid(row=0, column=1, sticky="ns")
        sh.grid(row=1, column=0, sticky="ew")

        info = ttk.Frame(outer)
        info.grid(row=3, column=0, sticky="ew", pady=(4, 0))
        self.sem_status_label = ttk.Label(info, text="Estado: No analizado")
        self.sem_status_label.pack(side="left")

        zoom_box = ttk.Frame(info)
        zoom_box.pack(side="right")
        ttk.Button(zoom_box, text="Zoom -",  command=lambda: self._zoom_sem(0.9)).pack(side="left", padx=2)
        ttk.Button(zoom_box, text="Zoom +",  command=lambda: self._zoom_sem(1.1)).pack(side="left", padx=2)
        ttk.Button(zoom_box, text="Centrar", command=self._center_sem).pack(side="left", padx=2)

        self._sem_scale = 1.0

    def _setup_tac_tab(self, parent):
        outer = ttk.Frame(parent, padding=8)
        outer.pack(fill="both", expand=True)
        outer.rowconfigure(1, weight=1)
        outer.columnconfigure(0, weight=1)

        ttk.Label(outer, text="CÓDIGO INTERMEDIO — Código de Tres Direcciones (TAC):",
                  style="Section.TLabel").grid(row=0, column=0, sticky="w", pady=(0, 6))

        tac_frame = ttk.Frame(outer)
        tac_frame.grid(row=1, column=0, sticky="nsew")
        tac_frame.rowconfigure(0, weight=1)
        tac_frame.columnconfigure(0, weight=1)

        self.tac_box = scrolledtext.ScrolledText(
            tac_frame, wrap="none", font=("Consolas", 11),
            bg="#f0f4ff", foreground="#00008b")
        self.tac_box.grid(row=0, column=0, sticky="nsew")
        self.tac_box.configure(state="disabled")

        info = ttk.Frame(outer)
        info.grid(row=2, column=0, sticky="ew", pady=(6, 0))
        self.tac_status_label = ttk.Label(info, text="Estado: No generado")
        self.tac_status_label.pack(side="left", padx=(0, 20))
        self.tac_count_label  = ttk.Label(info, text="Instrucciones: 0")
        self.tac_count_label.pack(side="left")

        ttk.Button(info, text="Copiar TAC", command=self._copy_tac).pack(side="right", padx=3)
        ttk.Button(info, text="Guardar TAC…", command=self._save_tac).pack(side="right", padx=3)

    def _setup_opt_tab(self, parent):
        outer = ttk.Frame(parent, padding=8)
        outer.pack(fill="both", expand=True)
        outer.rowconfigure(1, weight=1)
        outer.columnconfigure(0, weight=1)

        ttk.Label(outer, text="CÓDIGO OPTIMIZADO — Después de constant folding/propagation:",
                  style="Section.TLabel").grid(row=0, column=0, sticky="w", pady=(0, 6))

        opt_frame = ttk.Frame(outer)
        opt_frame.grid(row=1, column=0, sticky="nsew")
        opt_frame.rowconfigure(0, weight=1)
        opt_frame.columnconfigure(0, weight=1)

        self.opt_box = scrolledtext.ScrolledText(
            opt_frame, wrap="none", font=("Consolas", 11),
            bg="#f0fff0", foreground="#006400")
        self.opt_box.grid(row=0, column=0, sticky="nsew")
        self.opt_box.configure(state="disabled")

        info = ttk.Frame(outer)
        info.grid(row=2, column=0, sticky="ew", pady=(6, 0))
        self.opt_status_label = ttk.Label(info, text="Estado: No optimizado")
        self.opt_status_label.pack(side="left", padx=(0, 20))
        self.opt_count_label  = ttk.Label(info, text="Instrucciones: 0")
        self.opt_count_label.pack(side="left")

        ttk.Button(info, text="Copiar", command=self._copy_opt).pack(side="right", padx=3)

    def _setup_asm_tab(self, parent):
        outer = ttk.Frame(parent, padding=8)
        outer.pack(fill="both", expand=True)
        outer.rowconfigure(1, weight=1)
        outer.columnconfigure(0, weight=1)

        ttk.Label(outer, text="CÓDIGO ENSAMBLADOR — NASM x86 (32 bits):",
                  style="Section.TLabel").grid(row=0, column=0, sticky="w", pady=(0, 6))

        asm_frame = ttk.Frame(outer)
        asm_frame.grid(row=1, column=0, sticky="nsew")
        asm_frame.rowconfigure(0, weight=1)
        asm_frame.columnconfigure(0, weight=1)

        self.asm_box = scrolledtext.ScrolledText(
            asm_frame, wrap="none", font=("Consolas", 11),
            bg="#f4f4f4", foreground="#000000")
        self.asm_box.grid(row=0, column=0, sticky="nsew")
        self.asm_box.configure(state="disabled")

        info = ttk.Frame(outer)
        info.grid(row=2, column=0, sticky="ew", pady=(6, 0))
        self.asm_status_label = ttk.Label(info, text="Estado: No generado")
        self.asm_status_label.pack(side="left")

        ttk.Button(info, text="Copiar ASM", command=self._copy_asm).pack(side="right", padx=3)
        ttk.Button(info, text="Guardar ASM…", command=self._save_asm).pack(side="right", padx=3)

    def _setup_exe_tab(self, parent):
        outer = ttk.Frame(parent, padding=8)
        outer.pack(fill="both", expand=True)
        outer.columnconfigure(0, weight=1)
        outer.rowconfigure(3, weight=1)

        ttk.Label(outer, text="GENERACIÓN DE EJECUTABLE — Compilar y ejecutar:",
                  style="Section.TLabel").grid(row=0, column=0, sticky="w", pady=(0, 6))

        # ── Panel de configuración ──────────────────────────────────────
        frame = ttk.LabelFrame(outer, text="Configuración de salida", padding=10)
        frame.grid(row=1, column=0, sticky="ew", pady=(0, 6))
        frame.columnconfigure(1, weight=1)

        # Fila 0: Carpeta de salida
        ttk.Label(frame, text="Carpeta de salida:").grid(
            row=0, column=0, sticky="w", padx=(0, 6), pady=3)

        self.exe_folder_var = tk.StringVar(value=os.path.expanduser("~\\Desktop"))
        folder_entry = ttk.Entry(frame, textvariable=self.exe_folder_var)
        folder_entry.grid(row=0, column=1, sticky="ew", padx=(0, 6), pady=3)

        ttk.Button(frame, text="📁 Examinar…",
                   command=self._browse_exe_folder).grid(row=0, column=2, pady=3)

        # Fila 1: Nombre del ejecutable
        ttk.Label(frame, text="Nombre del ejecutable:").grid(
            row=1, column=0, sticky="w", padx=(0, 6), pady=3)

        self.exe_name_var = tk.StringVar(value="programa.exe")
        name_entry = ttk.Entry(frame, textvariable=self.exe_name_var)
        name_entry.grid(row=1, column=1, sticky="ew", padx=(0, 6), pady=3)

        # Fila 2: Vista previa de la ruta completa
        ttk.Label(frame, text="Ruta completa:").grid(
            row=2, column=0, sticky="w", padx=(0, 6), pady=3)

        self.exe_path_preview = ttk.Label(
            frame, text="", foreground="#555555",
            font=("Consolas", 9), wraplength=480, anchor="w")
        self.exe_path_preview.grid(row=2, column=1, columnspan=2, sticky="ew", pady=3)

        # Actualizar vista previa en tiempo real
        self.exe_folder_var.trace_add("write", lambda *_: self._update_path_preview())
        self.exe_name_var.trace_add("write",   lambda *_: self._update_path_preview())
        self._update_path_preview()

        # Fila 3: Botón compilar
        ttk.Button(frame, text="🔨  Compilar a .EXE",
                   command=self.compile_exe).grid(
            row=3, column=0, columnspan=3, pady=(12, 4), ipadx=20, ipady=4)

        # ── Log de compilación ──────────────────────────────────────────
        log_frame = ttk.LabelFrame(outer, text="Log de compilación", padding=4)
        log_frame.grid(row=2, column=0, sticky="ew", pady=(0, 6))
        log_frame.columnconfigure(0, weight=1)

        self.exe_output = scrolledtext.ScrolledText(
            log_frame, wrap="word", font=("Consolas", 10), height=7,
            bg="#f8f8f8", foreground="#333333")
        self.exe_output.pack(fill="both", expand=True)
        self.exe_output.configure(state="disabled")

        # ── Acciones post-compilación ───────────────────────────────────
        btn_frame = ttk.Frame(outer)
        btn_frame.grid(row=3, column=0, sticky="nw")

        ttk.Button(btn_frame, text="▶  Ejecutar .EXE",
                   command=self.run_exe).pack(side="left", padx=(0, 6))
        ttk.Button(btn_frame, text="🗑  Limpiar log",
                   command=lambda: self._set_textbox(self.exe_output, "")).pack(side="left")

    def _setup_log_tab(self, parent):
        outer = ttk.Frame(parent, padding=8)
        outer.pack(fill="both", expand=True)
        outer.rowconfigure(1, weight=1)
        outer.columnconfigure(0, weight=1)

        ttk.Label(outer, text="ERRORES / LOG", style="Section.TLabel").grid(
            row=0, column=0, sticky="w", pady=(0, 6))

        self.log_box = scrolledtext.ScrolledText(outer, wrap="word", font=("Consolas", 10))
        self.log_box.grid(row=1, column=0, sticky="nsew")
        self.log_box.configure(state="disabled")

        btns = ttk.Frame(outer)
        btns.grid(row=2, column=0, sticky="ew", pady=(6, 0))
        ttk.Button(btns, text="Copiar", command=self.copy_log).pack(side="left", padx=3)
        ttk.Button(btns, text="Limpiar", command=self.clear_log).pack(side="left", padx=3)

    def _bind_shortcuts(self):
        self.root.bind("<Control-l>", lambda e: self.analyze_lexical())
        self.root.bind("<Control-p>", lambda e: self.analyze_syntax())
        self.root.bind("<Control-t>", lambda e: self.show_symbol_table())
        self.root.bind("<Control-s>", lambda e: self.analyze_semantic())
        self.root.bind("<Control-i>", lambda e: self.generate_tac())
        self.root.bind("<Control-o>", lambda e: self.optimize_tac())
        self.root.bind("<Control-a>", lambda e: self.generate_assembly())
        self.root.bind("<Control-k>", lambda e: self.clear_all())

    # ================================================================
    # FILE I/O
    # ================================================================

    def open_file(self):
        path = filedialog.askopenfilename(
            title="Abrir archivo",
            filetypes=[("Código", "*.txt *.code *.ml *.c *.js *.py"), ("Todos", "*.*")])
        if not path:
            return
        try:
            with open(path, "r", encoding="utf-8") as f:
                code = f.read()
            self.code_editor.delete("1.0", "end")
            self.code_editor.insert("1.0", code)
            self._set_status(f"Abriste: {path}")
        except Exception as e:
            messagebox.showerror("Error", f"No se pudo abrir el archivo:\n{e}")

    def save_file(self):
        path = filedialog.asksaveasfilename(
            title="Guardar archivo", defaultextension=".txt",
            filetypes=[("Código", "*.txt"), ("Todos", "*.*")])
        if not path:
            return
        try:
            with open(path, "w", encoding="utf-8") as f:
                f.write(self.get_code())
            self._set_status(f"Guardado: {path}")
        except Exception as e:
            messagebox.showerror("Error", f"No se pudo guardar:\n{e}")

    def _copy_tac(self):
        text = self.tac_box.get("1.0", "end-1c")
        self.root.clipboard_clear()
        self.root.clipboard_append(text)
        self._set_status("TAC copiado al portapapeles.")

    def _save_tac(self):
        path = filedialog.asksaveasfilename(
            title="Guardar código intermedio", defaultextension=".tac",
            filetypes=[("TAC", "*.tac"), ("Texto", "*.txt"), ("Todos", "*.*")])
        if not path:
            return
        try:
            with open(path, "w", encoding="utf-8") as f:
                f.write(self.tac_box.get("1.0", "end-1c"))
            self._set_status(f"TAC guardado: {path}")
        except Exception as e:
            messagebox.showerror("Error", f"No se pudo guardar:\n{e}")

    def _copy_opt(self):
        text = self.opt_box.get("1.0", "end-1c")
        self.root.clipboard_clear()
        self.root.clipboard_append(text)
        self._set_status("TAC optimizado copiado.")

    def _copy_asm(self):
        text = self.asm_box.get("1.0", "end-1c")
        self.root.clipboard_clear()
        self.root.clipboard_append(text)
        self._set_status("Código ensamblador copiado.")

    def _save_asm(self):
        path = filedialog.asksaveasfilename(
            title="Guardar código ensamblador", defaultextension=".asm",
            filetypes=[("NASM", "*.asm"), ("Texto", "*.txt"), ("Todos", "*.*")])
        if not path:
            return
        try:
            with open(path, "w", encoding="utf-8") as f:
                f.write(self.asm_box.get("1.0", "end-1c"))
            self._set_status(f"ASM guardado: {path}")
        except Exception as e:
            messagebox.showerror("Error", f"No se pudo guardar:\n{e}")

    # ================================================================
    # EJEMPLOS
    # ================================================================

    def _load_example_code(self):
        code = (
            "// ============================================\n"
            "// Compiladores - Proyecto Final\n"
            "// Ejemplo de demostracion ejecutable\n"
            "// ============================================\n\n"
            "// Variables y operaciones aritmeticas\n"
            "int a = 10;\n"
            "int b = 3;\n"
            "int suma = a + b;\n"
            "int resta = a - b;\n"
            "int multi = a * b;\n\n"
            "// Condicional\n"
            "if (suma > 10) {\n"
            '    print("La suma supera 10");\n'
            "} else {\n"
            '    print("La suma no supera 10");\n'
            "}\n\n"
            "// Ciclo while\n"
            "int contador = 0;\n"
            "while (contador < 3) {\n"
            '    print("Iteracion activa");\n'
            "    contador = contador + 1;\n"
            "}\n\n"
            'print("Compilacion exitosa");'
        )
        self.code_editor.delete("1.0", "end")
        self.code_editor.insert("1.0", code)

    def _load_simple_assignment(self):
        self.code_editor.delete("1.0", "end")
        self.code_editor.insert("1.0", "int a = 5;\nint b = 3;\nint c = a + b;\n")

    def _load_arithmetic_example(self):
        self.code_editor.delete("1.0", "end")
        self.code_editor.insert(
            "1.0",
            "// ============================================\n"
            "// DEMO: Optimizacion de codigo\n"
            "// Compara las pestanas TAC vs Optimizado\n"
            "// para ver la reduccion de instrucciones\n"
            "// ============================================\n\n"
            "// Constant Folding: 4+6 se calcula en compilacion\n"
            "int x = 4 + 6;\n\n"
            "// Constant Propagation: x ya vale 10, y = 10*2 = 20\n"
            "int y = x * 2;\n\n"
            "// Folding encadenado: z = 20 - 5 = 15\n"
            "int z = y - 5;\n\n"
            "// Constante pura: w = 9 directo\n"
            "int w = 3 * 3;\n\n"
            "// La condicion se resuelve con valor conocido\n"
            "if (z > 10) {\n"
            '    print("Constante evaluada en compilacion");\n'
            "} else {\n"
            '    print("Rama no alcanzada");\n'
            "}\n\n"
            "// Limite calculado por folding: 2+1 = 3\n"
            "int i = 0;\n"
            "int limite = 2 + 1;\n"
            "while (i < limite) {\n"
            '    print("Iteracion");\n'
            "    i = i + 1;\n"
            "}\n"
        )

    def _load_control_example(self):
        self.code_editor.delete("1.0", "end")
        self.code_editor.insert(
            "1.0",
            "int edad = 18;\n"
            "if (edad >= 18) {\n"
            '    print("Mayor de edad");\n'
            "} else {\n"
            '    print("Menor de edad");\n'
            "}\n"
            "int contador = 0;\n"
            "while (contador < 5) {\n"
            '    print("Iteracion");\n'
            "    contador = contador + 1;\n"
            "}\n")

    def _load_complete_example(self):
        self.code_editor.delete("1.0", "end")
        self.code_editor.insert(
            "1.0",
            "// ============================================\n"
            "// DEMO: Factorial de 5 usando ciclo while\n"
            "// Proyecto Final - Compiladores\n"
            "// ============================================\n\n"
            "int n = 5;\n"
            "int resultado = 1;\n"
            "int i = 1;\n\n"
            "// Calcular n!\n"
            "while (i <= n) {\n"
            "    resultado = resultado * i;\n"
            "    i = i + 1;\n"
            "}\n\n"
            'print("Calculo de factorial completado");\n\n'
            "// Verificar si el resultado supera 100\n"
            "if (resultado > 100) {\n"
            '    print("El resultado supera 100");\n'
            "} else {\n"
            '    print("El resultado es menor o igual a 100");\n'
            "}\n\n"
            'print("Fin del programa");'
        )

    def _load_semantic_error_example(self):
        self.code_editor.delete("1.0", "end")
        self.code_editor.insert(
            "1.0",
            "// Este código contiene errores semánticos intencionales\n"
            "int x = 10;\n"
            'int y = "hola";        // ERROR: tipo incompatible (string -> int)\n'
            "z = 5;                 // ERROR: variable z no declarada\n"
            "int x = 20;            // ERROR: x ya fue declarada\n"
            "float pi = 3.14;\n"
            "int total = x + pi;   // OK: coerción int<-float permitida\n"
            'string msg = "hola";\n'
            "int bad = msg + x;    // ERROR: string + int no válido para int\n"
            'print("Resultado: " + total);\n'
        )

    # ================================================================
    # HELPERS GENERALES
    # ================================================================

    def _set_status(self, msg: str):
        self.status.config(text=msg)

    def _set_textbox(self, widget, content: str):
        """Actualiza el contenido de un ScrolledText deshabilitado en una sola llamada."""
        widget.configure(state="normal")
        widget.delete("1.0", "end")
        widget.insert("1.0", content)
        widget.configure(state="disabled")

    def get_code(self) -> str:
        return self.code_editor.get("1.0", "end-1c")

    def log(self, msg: str):
        self.log_box.configure(state="normal")
        self.log_box.insert("end", msg + "\n")
        self.log_box.see("end")
        self.log_box.configure(state="disabled")

    def clear_log(self):
        self.log_box.configure(state="normal")
        self.log_box.delete("1.0", "end")
        self.log_box.configure(state="disabled")

    def copy_log(self):
        text = self.log_box.get("1.0", "end-1c")
        self.root.clipboard_clear()
        self.root.clipboard_append(text)
        self._set_status("Log copiado al portapapeles.")

    # ================================================================
    # FLUJO PASO A PASO (10 pasos)
    # ================================================================

    def next_step(self):
        steps = [
            (self.editor_tab,  "Analizar Léxico ▶",     "Paso 1: Edita el código y haz clic en el siguiente paso."),
            (self.lex_tab,     "Analizar Sintaxis ▶",   "Paso 2: Léxico listo. Siguiente: sintaxis."),
            (self.tree_tab,    "Tabla Símbolos ▶",       "Paso 3: Árbol sintáctico generado."),
            (self.sym_tab,     "Semántico ▶",            "Paso 4: Tabla de símbolos lista."),
            (self.sem_tab,     "Cód. Intermedio ▶",      "Paso 5: Análisis semántico. Revisa errores y árbol anotado."),
            (self.tac_tab,     "Optimizar ▶",            "Paso 6: Código intermedio generado."),
            (self.opt_tab,     "Ensamblador ▶",          "Paso 7: Código optimizado."),
            (self.asm_tab,     "Ejecutable ▶",           "Paso 8: Código ensamblador NASM."),
            (self.exe_tab,     "Reiniciar ↺",            "Paso 9: Compilar y ejecutar .EXE."),
        ]
        actions = [
            lambda: None,
            self.analyze_lexical,
            self.analyze_syntax,
            self.show_symbol_table,
            self.analyze_semantic,
            self.generate_tac,
            self.optimize_tac,
            self.generate_assembly,
            lambda: self.notebook.select(self.exe_tab),
        ]

        if self.current_step < len(steps):
            tab, btn_text, status_msg = steps[self.current_step]
            actions[self.current_step]()
            self.notebook.select(tab)
            self.btn_next.config(text=btn_text)
            self._set_status(status_msg)
            self.current_step += 1
        else:
            self.current_step = 0
            self.btn_next.config(text="Siguiente Paso ▶")
            self.notebook.select(self.info_tab)
            self._set_status("Proceso reiniciado.")

    # ================================================================
    # ANÁLISIS LÉXICO
    # ================================================================

    def analyze_lexical(self):
        self._clear_token_tree()
        self.clear_log()
        code = self.get_code()
        if not code.strip():
            messagebox.showwarning("Advertencia", "El editor está vacío.")
            return

        reset_lexer(self.lexer, code)
        token_count = 0
        id_counts: Dict[str, int] = {}

        while True:
            tok = self.lexer.token()
            if not tok:
                break
            token_count += 1
            lexeme = f"\"{tok.value}\"" if tok.type == "STRING" else tok.value
            value  = str(tok.value) if tok.type in ("NUMBER", "STRING") else "-"
            col    = find_column(code, tok)
            self.token_tree.insert("", "end",
                values=(token_count, tok.type, lexeme, value, tok.lineno, col))
            if tok.type == "ID":
                id_counts[tok.value] = id_counts.get(tok.value, 0) + 1

        if self.lexer.errors:
            for ch, line, col in self.lexer.errors:
                self.log(f"[LÉXICO] Caracter ilegal '{ch}' en línea {line}, columna {col}")
            self.notebook.select(self.log_tab)

        self.symbols.clear()
        for name, cnt in sorted(id_counts.items()):
            self.symbols[name] = SymbolInfo(name=name, refs=cnt)

        self.token_count_label.config(text=f"Total de tokens: {token_count}")
        self.lex_status_label.config(
            text="Estado: OK" if not self.lexer.errors else "Estado: Con errores")
        self._set_status(f"Léxico: {token_count} tokens.")

    def _clear_token_tree(self):
        for item in self.token_tree.get_children():
            self.token_tree.delete(item)
        self.token_count_label.config(text="Total de tokens: 0")
        self.lex_status_label.config(text="Estado: No analizado")

    # ================================================================
    # ANÁLISIS SINTÁCTICO
    # ================================================================

    def analyze_syntax(self):
        self.tree_canvas.delete("all")
        self._tree_scale = 1.0
        code = self.get_code()
        if not code.strip():
            messagebox.showwarning("Advertencia", "El editor está vacío.")
            return

        ast, parse_error, lex_errors = parse_code(self.parser, self.lexer, code)
        self.ast = ast
        self.semantic_ok = False

        if lex_errors:
            self.clear_log()
            for ch, line, col in lex_errors:
                self.log(f"[LÉXICO] Caracter ilegal '{ch}' en línea {line}, columna {col}")

        if parse_error or ast is None:
            self.log(f"[SINTAXIS] {parse_error or 'No se pudo construir el árbol.'}")
            self.syn_status_label.config(text=f"Estado: {parse_error or 'Error'}")
            self.notebook.select(self.log_tab)
            self._set_status("Sintaxis: error.")
            return

        self.syn_status_label.config(text="Estado: Árbol generado ✔")
        self._set_status("Sintaxis: OK.")
        self._update_symbols_from_ast()
        self._draw_ast()

    def _update_symbols_from_ast(self):
        def precollect(node):
            tag = node[0]
            if tag == "DECLARE":
                _, _, name, _, _ = node
                self.symbols.setdefault(name, SymbolInfo(name=name))
            elif tag == "ASSIGN":
                _, name, _, _ = node
                self.symbols.setdefault(name, SymbolInfo(name=name))
        walk_ast(self.ast, precollect)

        env: Dict[str, Any] = {}
        for info in self.symbols.values():
            info.refs = 0

        def visit(node):
            tag = node[0]
            if tag == "DECLARE":
                _, tname, name, expr, line = node
                info = self.symbols.get(name) or SymbolInfo(name=name)
                info.type_name = tname
                info.decl_line = line
                if expr is not None:
                    v = eval_expr(expr, env)
                    info.value = format_value(v) if v is not None else "expresión"
                    if v is not None:
                        env[name] = v
                else:
                    info.value = "?"
                self.symbols[name] = info
            elif tag == "ASSIGN":
                _, name, expr, line = node
                info = self.symbols.get(name) or SymbolInfo(name=name)
                v = eval_expr(expr, env)
                info.value = format_value(v) if v is not None else "expresión"
                if v is not None:
                    env[name] = v
                self.symbols[name] = info
            elif tag == "ID":
                name = node[1]
                info = self.symbols.get(name) or SymbolInfo(name=name)
                info.refs += 1
                self.symbols[name] = info

        walk_ast(self.ast, visit)

    # ================================================================
    # TABLA DE SÍMBOLOS
    # ================================================================

    def show_symbol_table(self):
        for item in self.sym_tree.get_children():
            self.sym_tree.delete(item)

        if not self.symbols:
            self.sym_tree.insert("", "end", values=("", "(vacío)", "", "", "", "", "", ""))
            self.sym_count_label.config(text="Total de símbolos: 0")
            self._set_status("Tabla de símbolos vacía.")
            return

        addr = 0
        items = sorted(self.symbols.values(), key=lambda s: s.name.lower())
        for idx, info in enumerate(items, start=1):
            declared = "Sí" if info.is_declared else "No"
            line     = info.decl_line if info.decl_line is not None else "-"
            tname    = info.type_name
            size     = TYPE_SIZE.get(tname, 4)
            row_addr = addr if info.is_declared else "-"
            if info.is_declared:
                addr += size
            self.sym_tree.insert("", "end",
                values=(idx, info.name, declared, tname, info.value, line, info.refs, row_addr))

        self.sym_count_label.config(text=f"Total de símbolos: {len(items)}")
        self._set_status(f"Tabla de símbolos: {len(items)} items.")

    # ================================================================
    # ANÁLISIS SEMÁNTICO
    # ================================================================

    def analyze_semantic(self):
        if self.ast is None:
            messagebox.showwarning(
                "Advertencia",
                "Primero realiza el análisis sintáctico (Ctrl+P).")
            return

        self.sem_errors_box.configure(state="normal")
        self.sem_errors_box.delete("1.0", "end")

        self.semantic_analyzer = SemanticAnalyzer()
        ok = self.semantic_analyzer.analyze(self.ast)
        self.semantic_ok = ok

        errors = self.semantic_analyzer.errors
        if errors:
            for e in errors:
                color_tag = "warn" if e.is_warning else "err"
                self.sem_errors_box.insert("end", str(e) + "\n", color_tag)
            self.sem_errors_box.tag_configure("err",  foreground="#b30000")
            self.sem_errors_box.tag_configure("warn", foreground="#b36200")
        else:
            self.sem_errors_box.insert("end",
                "✔ Sin errores semánticos. El código es semánticamente correcto.\n",
                "ok")
            self.sem_errors_box.tag_configure("ok", foreground="#1a7a1a")

        self.sem_errors_box.configure(state="disabled")

        summary = self.semantic_analyzer.summary()
        self.sem_status_label.config(text=f"Estado: {summary}")
        self._set_status(f"Semántico: {summary}")

        for e in errors:
            self.log(str(e))

        self._draw_semantic_tree()
        self.notebook.select(self.sem_tab)

    def _draw_semantic_tree(self):
        self.sem_canvas.delete("all")
        self._sem_scale = 1.0

        if not self.ast:
            self.sem_canvas.create_text(
                400, 200, text="No hay árbol para mostrar.", font=("Arial", 14), fill="gray")
            return

        H_GAP  = 30
        V_GAP  = 95
        PAD_X  = 12
        MIN_W  = 80
        NODE_H = 38
        MARGIN = 45
        node_types = self.semantic_analyzer.node_types
        error_nodes = set()

        class VNode:
            __slots__ = ("label", "sub_label", "children", "kind", "w", "sub_w", "x", "y", "has_error")
            def __init__(self, label, sub_label="", children=None, kind="stmt", has_error=False):
                self.label     = label
                self.sub_label = sub_label
                self.children  = children or []
                self.kind      = kind
                self.has_error = has_error
                self.w = self.sub_w = self.x = self.y = 0

        def cut(s, n=24):
            s = str(s)
            return s if len(s) <= n else s[:n] + "…"

        def inferred(node) -> str:
            t = node_types.get(id(node), "")
            return t if t else ""

        def to_vnode(ast) -> Optional[VNode]:
            if ast is None:
                return None
            if isinstance(ast, list):
                kids = [to_vnode(x) for x in ast if x is not None]
                kids = [k for k in kids if k is not None]
                return VNode("BLOQUE", "", kids, kind="block")
            if not isinstance(ast, tuple) or not ast:
                return VNode(cut(ast), "", [], kind="value")

            tag  = ast[0]
            inf  = inferred(ast)
            type_label = f":{inf}" if inf and inf not in ("void","") else ""
            err  = (inf == "unknown")

            if tag == "PROGRAM":
                return VNode("PROGRAM", "", [to_vnode(ast[1])], "stmt", err)

            if tag == "BLOCK":
                _, stmts, line = ast
                kids = [to_vnode(x) for x in stmts if x is not None]
                kids = [k for k in kids if k is not None]
                return VNode(f"BLOCK(L{line})", "", kids, "block", err)

            if tag == "DECLARE":
                _, tname, name, expr, line = ast
                kids = [to_vnode(expr)] if expr else []
                kids = [k for k in kids if k is not None]
                return VNode(cut(f"DECL {tname}"), cut(name, 18), kids, "stmt", err)

            if tag == "ASSIGN":
                _, name, expr, line = ast
                return VNode(cut(f"ASSIGN"), cut(name, 18),
                             [n for n in [to_vnode(expr)] if n], "stmt", err)

            if tag == "PRINT":
                _, expr, line = ast
                return VNode("PRINT", f"(L{line})",
                             [n for n in [to_vnode(expr)] if n], "stmt", err)

            if tag == "IF":
                _, cond, then_blk, else_blk, line = ast
                kids = [to_vnode(cond), to_vnode(then_blk)]
                if else_blk:
                    kids.append(to_vnode(else_blk))
                kids = [k for k in kids if k is not None]
                return VNode(f"IF(L{line})", "", kids, "stmt", err)

            if tag == "WHILE":
                _, cond, body, line = ast
                kids = [to_vnode(cond), to_vnode(body)]
                kids = [k for k in kids if k is not None]
                return VNode(f"WHILE(L{line})", "", kids, "stmt", err)

            if tag == "EXPR_STMT":
                _, expr, line = ast
                kids = [n for n in [to_vnode(expr)] if n]
                return VNode(f"EXPR(L{line})", type_label, kids, "stmt", err)

            if tag == "BIN_OP":
                _, op, left, right = ast
                kids = [n for n in [to_vnode(left), to_vnode(right)] if n]
                return VNode(op, type_label, kids, "op", err)

            if tag == "UNARY_OP":
                _, op, expr = ast
                kids = [n for n in [to_vnode(expr)] if n]
                return VNode(f"U:{op}", type_label, kids, "op", err)

            if tag == "COMPARE":
                _, op, left, right = ast
                kids = [n for n in [to_vnode(left), to_vnode(right)] if n]
                return VNode(op, ":bool", kids, "op", err)

            if tag == "ID":
                _, name, line = ast
                return VNode(cut(name), type_label, [], "value", err)

            if tag == "NUM":
                _, val, line = ast
                return VNode(cut(str(val)), type_label, [], "value", err)

            if tag == "STR":
                _, val, line = ast
                return VNode(cut(f'"{val}"', 20), ":str", [], "value", err)

            if tag == "BOOL":
                _, val, line = ast
                return VNode("true" if val else "false", ":bool", [], "value", err)

            if tag == "EMPTY":
                return VNode("EMPTY", "", [], "stmt", False)

            kids = [n for n in [to_vnode(x) for x in ast[1:] if x is not None] if n]
            return VNode(cut(tag), type_label, kids, "stmt", err)

        root = to_vnode(self.ast)
        if root is None:
            return

        def measure(node: VNode):
            fw = self.tree_font.measure(node.label)
            sw = self.tree_font.measure(node.sub_label) if node.sub_label else 0
            node.w = max(MIN_W, max(fw, sw) + PAD_X * 2)
            for ch in node.children:
                measure(ch)
            if not node.children:
                node.sub_w = node.w
            else:
                total = sum(ch.sub_w for ch in node.children) + H_GAP * (len(node.children) - 1)
                node.sub_w = max(node.w, total)

        def layout(node: VNode, left_x: float, top_y: float):
            node.y = top_y
            if not node.children:
                node.x = left_x + node.sub_w / 2
                return
            total = sum(ch.sub_w for ch in node.children) + H_GAP * (len(node.children) - 1)
            start = left_x + (node.sub_w - total) / 2
            cur   = start
            for ch in node.children:
                layout(ch, cur, top_y + V_GAP)
                cur += ch.sub_w + H_GAP
            node.x = left_x + node.sub_w / 2

        def node_fill(node: VNode):
            # Paleta morada/ámbar — distinta al árbol sintáctico (azul/verde)
            if node.has_error:
                return "#ffd0d0", "rectangle"
            if node.kind == "value":
                return "#fff0b3", "oval"      # ámbar claro para literales/IDs
            if node.kind == "op":
                return "#e8d5f5", "oval"      # lila para operadores
            if node.kind == "block":
                return "#f0e6ff", "rectangle" # lavanda para bloques
            return "#d4e8ff", "rectangle"     # azul suave para sentencias

        def draw_edges(node: VNode):
            for ch in node.children:
                self.sem_canvas.create_line(
                    node.x, node.y + NODE_H / 2,
                    ch.x, ch.y - NODE_H / 2, width=1, fill="#555555")
                draw_edges(ch)

        def draw_nodes(node: VNode):
            fill, shape = node_fill(node)
            outline = "#cc0000" if node.has_error else "black"
            x, y    = node.x, node.y
            x1, y1  = x - node.w / 2, y - NODE_H / 2
            x2, y2  = x + node.w / 2, y + NODE_H / 2
            if shape == "rectangle":
                self.sem_canvas.create_rectangle(x1, y1, x2, y2, fill=fill, outline=outline, width=1+(node.has_error))
            else:
                self.sem_canvas.create_oval(x1, y1, x2, y2, fill=fill, outline=outline, width=1+(node.has_error))

            mid_y = y - 5 if node.sub_label else y
            self.sem_canvas.create_text(x, mid_y, text=node.label, font=self.tree_font)
            if node.sub_label:
                color = "#cc0000" if node.has_error else "#005580"
                self.sem_canvas.create_text(
                    x, y + 9, text=node.sub_label,
                    font=("Arial", 8), fill=color)
            for ch in node.children:
                draw_nodes(ch)

        measure(root)
        layout(root, MARGIN, MARGIN)
        draw_edges(root)
        draw_nodes(root)

        lx, ly = 10, 10
        self.sem_canvas.create_rectangle(lx, ly, lx+14, ly+14, fill="#ffd0d0", outline="#cc0000")
        self.sem_canvas.create_text(lx+18, ly+7, text="Nodo con error semántico",
                                    font=("Arial", 8), anchor="w", fill="#8b0000")
        self.sem_canvas.create_rectangle(lx, ly+18, lx+14, ly+32, fill="#fff0b3", outline="black")
        self.sem_canvas.create_text(lx+18, ly+25, text="Valor/literal (con tipo inferido)",
                                    font=("Arial", 8), anchor="w")
        self.sem_canvas.create_oval(lx, ly+36, lx+14, ly+50, fill="#e8d5f5", outline="black")
        self.sem_canvas.create_text(lx+18, ly+43, text="Operador (con tipo resultado)",
                                    font=("Arial", 8), anchor="w")

        self._update_sem_scroll()

    # ================================================================
    # CÓDIGO INTERMEDIO (TAC)
    # ================================================================

    def generate_tac(self):
        if self.ast is None:
            messagebox.showwarning(
                "Advertencia",
                "Primero realiza el análisis sintáctico (Ctrl+P).")
            return

        self.tac_generator = TACGenerator()
        instrs = self.tac_generator.generate(self.ast)
        self.tac_instructions = instrs

        formatted = self.tac_generator.format_code()
        self._set_textbox(self.tac_box, formatted)
        self._colorize_tac()

        n = len(instrs)
        self.tac_count_label.config(text=f"Instrucciones: {n}")
        sem_note = " (con errores semánticos)" if self.semantic_analyzer.errors else ""
        self.tac_status_label.config(text=f"Estado: Generado{sem_note} ✔")
        self._set_status(f"Código intermedio: {n} instrucciones.")
        self.notebook.select(self.tac_tab)

    def _colorize_tac(self):
        self.tac_box.configure(state="normal")
        self.tac_box.tag_configure("comment", foreground="#5a8a5a")
        self.tac_box.tag_configure("label",   foreground="#8b008b", font=("Consolas", 11, "bold"))
        self.tac_box.tag_configure("keyword", foreground="#0000cd", font=("Consolas", 11, "bold"))
        self.tac_box.tag_configure("temp",    foreground="#8b4513")

        content = self.tac_box.get("1.0", "end")
        lines   = content.split("\n")

        for i, line in enumerate(lines, start=1):
            start = f"{i}.0"
            end   = f"{i}.end"
            stripped = line.strip()
            if stripped.startswith(";"):
                self.tac_box.tag_add("comment", start, end)
            elif stripped.endswith(":") and not stripped.startswith(" "):
                self.tac_box.tag_add("label", start, end)
            elif stripped.startswith(("if_false", "goto", "print")):
                kw_end = f"{i}.{line.index(stripped) + len(stripped.split()[0])}"
                self.tac_box.tag_add("keyword", start, kw_end)

        self.tac_box.configure(state="disabled")

    # ================================================================
    # PARTE 3 - OPTIMIZAR TAC
    # ================================================================

    def optimize_tac(self):
        if not self.tac_instructions:
            messagebox.showwarning("Advertencia", "Primero genera el código intermedio (Ctrl+I).")
            return

        self.tac_optimizer = TACOptimizer(self.tac_instructions)
        optimized = self.tac_optimizer.optimize()
        self.optimized_tac = optimized

        formatted = self.tac_optimizer.format_code()
        self._set_textbox(self.opt_box, formatted)

        self.opt_count_label.config(text=f"Instrucciones: {len(optimized)}")
        self.opt_status_label.config(text="Estado: Optimizado ✔")
        self._set_status(f"Optimización completada. Reducción: {len(self.tac_instructions) - len(optimized)} instr.")
        self.notebook.select(self.opt_tab)

    # ================================================================
    # PARTE 3 - GENERAR ENSAMBLADOR
    # ================================================================

    def generate_assembly(self):
        if not self.optimized_tac:
            # Si no se ha optimizado, usar el TAC original
            if not self.tac_instructions:
                messagebox.showwarning("Advertencia", "Primero genera el código intermedio (Ctrl+I).")
                return
            self.optimized_tac = self.tac_instructions

        self.asm_generator = ASMGenerator(self.optimized_tac)
        asm_code = self.asm_generator.generate()
        self.asm_code = asm_code

        self._set_textbox(self.asm_box, asm_code)

        self.asm_status_label.config(text="Estado: Ensamblador generado ✔")
        self._set_status("Código ensamblador NASM generado.")
        self.notebook.select(self.asm_tab)

    # ================================================================
    # PARTE 3 - COMPILAR A EXE
    # ================================================================

    # ── Helpers de ruta ────────────────────────────────────────────────

    def _update_path_preview(self):
        """Actualiza la etiqueta con la ruta completa resultante."""
        folder = self.exe_folder_var.get().strip()
        name   = self.exe_name_var.get().strip() or "programa.exe"
        if not name.lower().endswith(".exe"):
            name += ".exe"
        full = os.path.join(folder, name) if folder else name
        self.exe_path_preview.config(text=full)

    def _get_full_exe_path(self) -> str:
        """Devuelve la ruta completa al ejecutable según los campos actuales."""
        folder = self.exe_folder_var.get().strip()
        name   = self.exe_name_var.get().strip() or "programa.exe"
        if not name.lower().endswith(".exe"):
            name += ".exe"
        return os.path.join(folder, name) if folder else name

    def _browse_exe_folder(self):
        """Abre un diálogo para seleccionar (o crear) la carpeta de salida."""
        initial = self.exe_folder_var.get().strip()
        # Usar el escritorio como punto de partida si la ruta no existe
        if not os.path.isdir(initial):
            initial = os.path.expanduser("~")
        chosen = filedialog.askdirectory(
            title="Selecciona la carpeta donde guardar el ejecutable",
            initialdir=initial,
            mustexist=False          # permite escribir una nueva ruta a mano
        )
        if chosen:
            self.exe_folder_var.set(chosen)

    # ── Compilación ────────────────────────────────────────────────────

    def compile_exe(self):
        if not self.asm_code:
            messagebox.showwarning("Advertencia",
                                   "Primero genera el código ensamblador (Ctrl+A).")
            return

        full_path = self._get_full_exe_path()
        folder    = os.path.dirname(os.path.abspath(full_path))

        # Crear la carpeta si no existe
        folder_created = False
        if not os.path.isdir(folder):
            try:
                os.makedirs(folder, exist_ok=True)
                folder_created = True
            except OSError as e:
                messagebox.showerror(
                    "Error de carpeta",
                    f"No se pudo crear la carpeta:\n{folder}\n\n{e}")
                return

        # Actualizar log
        self.exe_output.configure(state="normal")
        self.exe_output.delete("1.0", "end")
        if folder_created:
            self.exe_output.insert("end", f"📁 Carpeta creada: {folder}\n")
        self.exe_output.insert("end", f"🔨 Compilando → {full_path}\n")
        self.exe_output.insert("end", "-" * 50 + "\n")
        self.exe_output.see("end")
        self.root.update()

        success, result = compile_asm_to_exe(self.asm_code, full_path)

        if success:
            self.exe_output.insert("end", f"✔  Compilación exitosa.\n")
            self.exe_output.insert("end", f"📄 Ejecutable: {result}\n")
            self.exe_output.insert("end", f"📂 Carpeta:    {folder}\n")
            self.exe_output.see("end")
            self.exe_output.configure(state="disabled")
            self.last_exe_path = result
            self._set_status(f"EXE generado: {result}")
        else:
            self.exe_output.insert("end", f"✘  Error de compilación:\n{result}\n")
            self.exe_output.see("end")
            self.exe_output.configure(state="disabled")
            self._set_status("Error al generar el ejecutable.")

    def run_exe(self):
        if hasattr(self, "last_exe_path") and os.path.exists(self.last_exe_path):
            run_exe(self.last_exe_path)
            self._set_status(f"Ejecutando {self.last_exe_path}...")
        else:
            messagebox.showwarning("Advertencia", "Primero compila el ejecutable.")

    def open_exe_folder(self):
        if hasattr(self, "last_exe_path"):
            folder = os.path.dirname(os.path.abspath(self.last_exe_path))
            if os.path.isdir(folder):
                os.startfile(folder)
            else:
                messagebox.showinfo("Info",
                    f"La carpeta ya no existe:\n{folder}")
        else:
            # Si aún no se compiló, abrir la carpeta seleccionada si existe
            folder = self.exe_folder_var.get().strip()
            if folder and os.path.isdir(folder):
                os.startfile(folder)
            else:
                messagebox.showinfo("Info",
                    "No se ha generado ningún ejecutable aún.")

    # ================================================================
    # ZOOM / SCROLL — ÁRBOLES
    # ================================================================

    def _zoom_tree(self, factor: float):
        self._tree_scale *= factor
        self.tree_canvas.scale("all", 0, 0, factor, factor)
        self._update_scroll_region()

    def _center_tree(self):
        self.tree_canvas.xview_moveto(0)
        self.tree_canvas.yview_moveto(0)

    def _update_scroll_region(self):
        self.tree_canvas.update_idletasks()
        bbox = self.tree_canvas.bbox("all")
        if bbox:
            self.tree_canvas.configure(
                scrollregion=(bbox[0]-30, bbox[1]-30, bbox[2]+30, bbox[3]+30))

    def _zoom_sem(self, factor: float):
        self._sem_scale *= factor
        self.sem_canvas.scale("all", 0, 0, factor, factor)
        self._update_sem_scroll()

    def _center_sem(self):
        self.sem_canvas.xview_moveto(0)
        self.sem_canvas.yview_moveto(0)

    def _update_sem_scroll(self):
        self.sem_canvas.update_idletasks()
        bbox = self.sem_canvas.bbox("all")
        if bbox:
            self.sem_canvas.configure(
                scrollregion=(bbox[0]-30, bbox[1]-30, bbox[2]+30, bbox[3]+30))

    # ================================================================
    # DIBUJO DEL ÁRBOL SINTÁCTICO
    # ================================================================

    def _draw_ast(self):
        self.tree_canvas.delete("all")
        if not self.ast:
            self.tree_canvas.create_text(
                400, 250, text="No hay árbol para mostrar.", font=("Arial", 14), fill="gray")
            self._update_scroll_region()
            return

        H_GAP  = 30
        V_GAP  = 90
        PAD_X  = 12
        MIN_W  = 70
        NODE_H = 36
        MARGIN = 40

        class Node:
            __slots__ = ("label", "children", "kind", "w", "sub_w", "x", "y")
            def __init__(self, label, children=None, kind="stmt"):
                self.label    = label
                self.children = children or []
                self.kind     = kind
                self.w = self.sub_w = self.x = self.y = 0

        def cut(s, n=26):
            s = str(s)
            return s if len(s) <= n else s[:n] + "…"

        def to_node(ast) -> Optional[Node]:
            if ast is None:
                return None
            if isinstance(ast, list):
                kids = [to_node(x) for x in ast]
                kids = [k for k in kids if k is not None]
                return Node("BLOCK", kids, kind="block")
            if not isinstance(ast, tuple) or not ast:
                return Node(cut(ast), [], kind="value")
            tag = ast[0]
            if tag == "PROGRAM":
                return Node("PROGRAM", [to_node(ast[1])], "stmt")
            if tag == "BLOCK":
                return Node("BLOCK", [to_node(x) for x in ast[1]], "block")
            if tag == "DECLARE":
                _, tname, name, expr, line = ast
                kids = [k for k in [to_node(expr)] if k]
                return Node(cut(f"DECLARE {tname} {name} (L{line})"), kids, "stmt")
            if tag == "ASSIGN":
                _, name, expr, line = ast
                return Node(cut(f"ASSIGN {name} (L{line})"), [to_node(expr)], "stmt")
            if tag == "PRINT":
                _, expr, line = ast
                return Node(cut(f"PRINT (L{line})"), [to_node(expr)], "stmt")
            if tag == "IF":
                _, cond, then_blk, else_blk, line = ast
                kids = [to_node(cond), to_node(then_blk)]
                if else_blk:
                    kids.append(to_node(else_blk))
                kids = [k for k in kids if k]
                return Node(cut(f"IF (L{line})"), kids, "stmt")
            if tag == "WHILE":
                _, cond, body, line = ast
                return Node(cut(f"WHILE (L{line})"), [to_node(cond), to_node(body)], "stmt")
            if tag == "EXPR_STMT":
                _, expr, line = ast
                return Node(cut(f"EXPR (L{line})"), [to_node(expr)], "stmt")
            if tag == "BIN_OP":
                _, op, left, right = ast
                return Node(op, [to_node(left), to_node(right)], "op")
            if tag == "UNARY_OP":
                _, op, expr = ast
                return Node(op, [to_node(expr)], "op")
            if tag == "COMPARE":
                _, op, left, right = ast
                return Node(op, [to_node(left), to_node(right)], "op")
            if tag == "ID":
                _, name, line = ast
                return Node(cut(f"{name} (L{line})"), [], "value")
            if tag in ("NUM", "STR", "BOOL"):
                _, val, line = ast
                return Node(cut(f"{format_value(val)} (L{line})"), [], "value")
            if tag == "EMPTY":
                _, line = ast
                return Node(cut(f"EMPTY (L{line})"), [], "stmt")
            kids = [to_node(x) for x in ast[1:] if x is not None]
            return Node(cut(tag), [k for k in kids if k is not None], "stmt")

        root = to_node(self.ast)

        def measure(node: Node):
            node.label = cut(node.label)
            w = self.tree_font.measure(node.label) + PAD_X * 2
            node.w = max(MIN_W, w)
            for ch in node.children:
                measure(ch)
            if not node.children:
                node.sub_w = node.w
            else:
                total = sum(ch.sub_w for ch in node.children) + H_GAP * (len(node.children) - 1)
                node.sub_w = max(node.w, total)

        def layout(node: Node, left_x: float, top_y: float):
            node.y = top_y
            if not node.children:
                node.x = left_x + node.sub_w / 2
                return
            total = sum(ch.sub_w for ch in node.children) + H_GAP * (len(node.children) - 1)
            start = left_x + (node.sub_w - total) / 2
            cur   = start
            for ch in node.children:
                layout(ch, cur, top_y + V_GAP)
                cur += ch.sub_w + H_GAP
            node.x = left_x + node.sub_w / 2

        def colors(kind):
            if kind == "value":  return ("#c9f7d6", "oval")
            if kind == "op":     return ("#d7f1ff", "oval")
            if kind == "block":  return ("#eeeeee", "rectangle")
            return ("#cfe0ff", "rectangle")

        def draw_edges(node: Node):
            for ch in node.children:
                self.tree_canvas.create_line(
                    node.x, node.y + NODE_H/2, ch.x, ch.y - NODE_H/2, width=1)
                draw_edges(ch)

        def draw_nodes(node: Node):
            fill, shape = colors(node.kind)
            x, y   = node.x, node.y
            x1, y1 = x - node.w/2, y - NODE_H/2
            x2, y2 = x + node.w/2, y + NODE_H/2
            if shape == "rectangle":
                self.tree_canvas.create_rectangle(x1, y1, x2, y2, fill=fill, outline="black")
            else:
                self.tree_canvas.create_oval(x1, y1, x2, y2, fill=fill, outline="black")
            self.tree_canvas.create_text(x, y, text=node.label, font=self.tree_font)
            for ch in node.children:
                draw_nodes(ch)

        if root is None:
            return
        measure(root)
        layout(root, MARGIN, MARGIN)
        draw_edges(root)
        draw_nodes(root)
        self._update_scroll_region()

    # ================================================================
    # LIMPIAR TODO
    # ================================================================

    def clear_all(self):
        self._clear_token_tree()
        for item in self.sym_tree.get_children():
            self.sym_tree.delete(item)
        self.sym_count_label.config(text="Total de símbolos: 0")
        self.tree_canvas.delete("all")
        self.syn_status_label.config(text="Estado: No analizado")

        self.sem_canvas.delete("all")
        self.sem_errors_box.configure(state="normal")
        self.sem_errors_box.delete("1.0", "end")
        self.sem_errors_box.configure(state="disabled")
        self.sem_status_label.config(text="Estado: No analizado")

        self.tac_box.configure(state="normal")
        self.tac_box.delete("1.0", "end")
        self.tac_box.configure(state="disabled")
        self.tac_status_label.config(text="Estado: No generado")
        self.tac_count_label.config(text="Instrucciones: 0")

        self.opt_box.configure(state="normal")
        self.opt_box.delete("1.0", "end")
        self.opt_box.configure(state="disabled")
        self.opt_status_label.config(text="Estado: No optimizado")
        self.opt_count_label.config(text="Instrucciones: 0")

        self.asm_box.configure(state="normal")
        self.asm_box.delete("1.0", "end")
        self.asm_box.configure(state="disabled")
        self.asm_status_label.config(text="Estado: No generado")

        self.exe_output.configure(state="normal")
        self.exe_output.delete("1.0", "end")
        self.exe_output.configure(state="disabled")

        self.ast = None
        self.symbols.clear()
        self.tac_instructions = []
        self.optimized_tac = []
        self.asm_code = ""
        self.semantic_ok = False
        self.current_step = 0
        self.clear_log()
        self._set_status("Listo (limpio).")


# ============================================================
# MAIN
# ============================================================

if __name__ == "__main__":
    root = tk.Tk()
    app  = AnalyzerApp(root)
    root.mainloop()