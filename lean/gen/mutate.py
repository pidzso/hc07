# python gen/mutate.py <file> <old> <new> <out>: writes a copy of <file> with one replacement.
import sys
f,a,b,o=sys.argv[1:]
s=open(f,encoding='utf-8').read(); assert s.count(a)==1,s.count(a)
open(o,'w',encoding='utf-8',newline='\n').write(s.replace(a,b))
