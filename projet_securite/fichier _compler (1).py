import tkinter as tk
from tkinter import ttk, messagebox, font
import ttkbootstrap as tb
from ttkbootstrap.constants import *
from PIL import Image, ImageTk, ImageDraw, ImageFilter
import os
import sys
import math
import random
from datetime import datetime
import base64
from io import BytesIO

# Implémentation de l'algorithme de Vigenère
def chiffrer_vigenere(texte, cle):
    texte_chiffre = ""
    for i in range(len(texte)):
        char = texte[i]
        if char.isalpha():
            shift = ord(cle[i % len(cle)].upper()) - ord('A')
            if char.isupper():
                texte_chiffre += chr((ord(char) + shift - ord('A')) % 26 + ord('A'))
            else:
                texte_chiffre += chr((ord(char) + shift - ord('a')) % 26 + ord('a'))
        else:
            texte_chiffre += char
    return texte_chiffre

def dechiffrer_vigenere(texte_chiffre, cle):
    texte_clair = ""
    for i in range(len(texte_chiffre)):
        char = texte_chiffre[i]
        if char.isalpha():
            shift = ord(cle[i % len(cle)].upper()) - ord('A')
            if char.isupper():
                texte_clair += chr((ord(char) - shift - ord('A')) % 26 + ord('A'))
            else:
                texte_clair += chr((ord(char) - shift - ord('a')) % 26 + ord('a'))
        else:
            texte_clair += char
    return texte_clair


#implimentation de hachage 
def right_rotate(value, amount):
    return ((value >> amount) | (value << (32 - amount))) & 0xFFFFFFFF

def sha256_custom(message):
    # Constantes initiales
    h = [
        0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
        0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19
    ]

    k = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1,
        0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
        0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786,
        0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147,
        0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
        0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a,
        0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
        0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
    ]

    # Prétraitement
    message = bytearray(message.encode('utf-8'))
    orig_len_bits = len(message) * 8
    message.append(0x80)
    while (len(message) * 8) % 512 != 448:
        message.append(0)
    message += orig_len_bits.to_bytes(8, byteorder='big')

    # Traitement par blocs de 512 bits
    for i in range(0, len(message), 64):
        w = [0] * 64
        chunk = message[i:i+64]
        for j in range(16):
            w[j] = int.from_bytes(chunk[j*4:(j*4)+4], 'big')
        for j in range(16, 64):
            s0 = right_rotate(w[j-15], 7) ^ right_rotate(w[j-15], 18) ^ (w[j-15] >> 3)
            s1 = right_rotate(w[j-2], 17) ^ right_rotate(w[j-2], 19) ^ (w[j-2] >> 10)
            w[j] = (w[j-16] + s0 + w[j-7] + s1) & 0xFFFFFFFF

        a, b, c, d, e, f, g, h0 = h

        for j in range(64):
            s1 = right_rotate(e, 6) ^ right_rotate(e, 11) ^ right_rotate(e, 25)
            ch = (e & f) ^ (~e & g)
            temp1 = (h0 + s1 + ch + k[j] + w[j]) & 0xFFFFFFFF
            s0 = right_rotate(a, 2) ^ right_rotate(a, 13) ^ right_rotate(a, 22)
            maj = (a & b) ^ (a & c) ^ (b & c)
            temp2 = (s0 + maj) & 0xFFFFFFFF

            h0 = g
            g = f
            f = e
            e = (d + temp1) & 0xFFFFFFFF
            d = c
            c = b
            b = a
            a = (temp1 + temp2) & 0xFFFFFFFF

        h = [
            (h[0] + a) & 0xFFFFFFFF,
            (h[1] + b) & 0xFFFFFFFF,
            (h[2] + c) & 0xFFFFFFFF,
            (h[3] + d) & 0xFFFFFFFF,
            (h[4] + e) & 0xFFFFFFFF,
            (h[5] + f) & 0xFFFFFFFF,
            (h[6] + g) & 0xFFFFFFFF,
            (h[7] + h0) & 0xFFFFFFFF,
        ]

    return ''.join(f'{x:08x}' for x in h)

# Implémentation de l'algorithme DES
def pkcs7_pad(data):
    pad_size = 8 - (len(data) % 8)
    return data + bytes([pad_size] * pad_size)

def pkcs7_unpad(data):
    pad_size = data[-1]
    if pad_size > 8:
        return data 
    for i in range(1, pad_size + 1):
        if data[-i] != pad_size:
            return data  
    return data[:-pad_size]

def generate_subkeys(key):
    pc1 = [
        57,49,41,33,25,17,9,
        1,58,50,42,34,26,18,
        10,2,59,51,43,35,27,
        19,11,3,60,52,44,36,
        63,55,47,39,31,23,15,
        7,62,54,46,38,30,22,
        14,6,61,53,45,37,29,
        21,13,5,28,20,12,4
    ]
    key_bits = []
    for byte in key:
        for i in reversed(range(8)):
            key_bits.append((byte >> i) & 1)
    permuted = [key_bits[i-1] for i in pc1]
    c0 = permuted[:28]
    d0 = permuted[28:]
    shift_schedule = [1,1,2,2,2,2,2,2,1,2,2,2,2,2,2,1]
    subkeys = []
    pc2 = [
        14,17,11,24,1,5,
        3,28,15,6,21,10,
        23,19,12,4,26,8,
        16,7,27,20,13,2,
        41,52,31,37,47,55,
        30,40,51,45,33,48,
        44,49,39,56,34,53,
        46,42,50,36,29,32
    ]
    for round in range(16):
        shift = shift_schedule[round]
        c0 = c0[shift:] + c0[:shift]
        d0 = d0[shift:] + d0[:shift]
        combined = c0 + d0
        subkey_bits = [combined[i-1] for i in pc2]
        subkey = 0
        for bit in subkey_bits:
            subkey = (subkey << 1) | bit
        subkeys.append(subkey.to_bytes(6, byteorder='big'))
    return subkeys

def des_encrypt_block(block, subkeys):
    ip_table = [
        58,50,42,34,26,18,10,2,
        60,52,44,36,28,20,12,4,
        62,54,46,38,30,22,14,6,
        64,56,48,40,32,24,16,8,
        57,49,41,33,25,17,9,1,
        59,51,43,35,27,19,11,3,
        61,53,45,37,29,21,13,5,
        63,55,47,39,31,23,15,7
    ]
    block_bits = []
    for byte in block:
        for i in reversed(range(8)):
            block_bits.append((byte >> i) & 1)
    ip_block = [block_bits[i-1] for i in ip_table]
    left = ip_block[:32]
    right = ip_block[32:]
    e_table = [
        32,1,2,3,4,5,
        4,5,6,7,8,9,
        8,9,10,11,12,13,
        12,13,14,15,16,17,
        16,17,18,19,20,21,
        20,21,22,23,24,25,
        24,25,26,27,28,29,
        28,29,30,31,32,1
    ]
    s_boxes = [
        [
            [14,4,13,1,2,15,11,8,3,10,6,12,5,9,0,7],
            [0,15,7,4,14,2,13,1,10,6,12,11,9,5,3,8],
            [4,1,14,8,13,6,2,11,15,12,9,7,3,10,5,0],
            [15,12,8,2,4,9,1,7,5,11,3,14,10,0,6,13]
        ],
        [
            [15,1,8,14,6,11,3,4,9,7,2,13,12,0,5,10],
            [3,13,4,7,15,2,8,14,12,0,1,10,6,9,11,5],
            [0,14,7,11,10,4,13,1,5,8,12,6,9,3,2,15],
            [13,8,10,1,3,15,4,2,11,6,7,12,0,5,14,9]
        ],
        [
            [10,0,9,14,6,3,15,5,1,13,12,7,11,4,2,8],
            [13,7,0,9,3,4,6,10,2,8,5,14,12,11,15,1],
            [13,6,4,9,8,15,3,0,11,1,2,12,5,10,14,7],
            [1,10,13,0,6,9,8,7,4,15,14,3,11,5,2,12]
        ],
        [
            [7,13,14,3,0,6,9,10,1,2,8,5,11,12,4,15],
            [13,8,11,5,6,15,0,3,4,7,2,12,1,10,14,9],
            [10,6,9,0,12,11,7,13,15,1,3,14,5,2,8,4],
            [3,15,0,6,10,1,13,8,9,4,5,11,12,7,2,14]
        ],
        [
            [2,12,4,1,7,10,11,6,8,5,3,15,13,0,14,9],
            [14,11,2,12,4,7,13,1,5,0,15,10,3,9,8,6],
            [4,2,1,11,10,13,7,8,15,9,12,5,6,3,0,14],
            [11,8,12,7,1,14,2,13,6,15,0,9,10,4,5,3]
        ],
        [
            [12,1,10,15,9,2,6,8,0,13,3,4,14,7,5,11],
            [10,15,4,2,7,12,9,5,6,1,13,14,0,11,3,8],
            [9,14,15,5,2,8,12,3,7,0,4,10,1,13,11,6],
            [4,3,2,12,9,5,15,10,11,14,1,7,6,0,8,13]
        ],
        [
            [4,11,2,14,15,0,8,13,3,12,9,7,5,10,6,1],
            [13,0,11,7,4,9,1,10,14,3,5,12,2,15,8,6],
            [1,4,11,13,12,3,7,14,10,15,6,8,0,5,9,2],
            [6,11,13,8,1,4,10,7,9,5,0,15,14,2,3,12]
        ],
        [
            [13,2,8,4,6,15,11,1,10,9,3,14,5,0,12,7],
            [1,15,13,8,10,3,7,4,12,5,6,11,0,14,9,2],
            [7,11,4,1,9,12,14,2,0,6,10,13,15,3,5,8],
            [2,1,14,7,4,10,8,13,15,12,9,0,3,5,6,11]
        ]
    ]
    p_table = [
        16,7,20,21,
        29,12,28,17,
        1,15,23,26,
        5,18,31,10,
        2,8,24,14,
        32,27,3,9,
        19,13,30,6,
        22,11,4,25
    ]
    for round in range(16):
        expanded = [right[i-1] for i in e_table]
        subkey = subkeys[round]
        subkey_bits = []
        for byte in subkey:
            for i in reversed(range(8)):
                subkey_bits.append((byte >> i) & 1)
        xor_result = [expanded[i] ^ subkey_bits[i] for i in range(48)]
        s_output = []
        for i in range(8):
            chunk = xor_result[i*6 : (i+1)*6]
            s_box = s_boxes[i]
            row = (chunk[0] << 1) | chunk[5]
            col = (chunk[1] << 3) | (chunk[2] << 2) | (chunk[3] << 1) | chunk[4]
            val = s_box[row][col]
            for j in reversed(range(4)):
                s_output.append((val >> j) & 1)
        p_permuted = [s_output[i-1] for i in p_table]
        new_right = [left[i] ^ p_permuted[i] for i in range(32)]
        left, right = right, new_right
    pre_output = right + left
    inverse_ip_table = [
        40,8,48,16,56,24,64,32,
        39,7,47,15,55,23,63,31,
        38,6,46,14,54,22,62,30,
        37,5,45,13,53,21,61,29,
        36,4,44,12,52,20,60,28,
        35,3,43,11,51,19,59,27,
        34,2,42,10,50,18,58,26,
        33,1,41,9,49,17,57,25
    ]
    final_perm = [pre_output[i-1] for i in inverse_ip_table]
    encrypted_block = 0
    for bit in final_perm:
        encrypted_block = (encrypted_block << 1) | bit
    return encrypted_block.to_bytes(8, byteorder='big')

def des_encrypt(plaintext, key):
    padded_text = pkcs7_pad(plaintext)
    subkeys = generate_subkeys(key)
    ciphertext = b''
    for i in range(0, len(padded_text), 8):
        block = padded_text[i:i+8]
        encrypted_block = des_encrypt_block(block, subkeys)
        ciphertext += encrypted_block
    return ciphertext

def des_decrypt_block(block, subkeys):
    ip_table = [
        58,50,42,34,26,18,10,2,
        60,52,44,36,28,20,12,4,
        62,54,46,38,30,22,14,6,
        64,56,48,40,32,24,16,8,
        57,49,41,33,25,17,9,1,
        59,51,43,35,27,19,11,3,
        61,53,45,37,29,21,13,5,
        63,55,47,39,31,23,15,7
    ]
    block_bits = []
    for byte in block:
        for i in reversed(range(8)):
            block_bits.append((byte >> i) & 1)
    ip_block = [block_bits[i-1] for i in ip_table]
    left = ip_block[:32]
    right = ip_block[32:]
    e_table = [
        32,1,2,3,4,5,
        4,5,6,7,8,9,
        8,9,10,11,12,13,
        12,13,14,15,16,17,
        16,17,18,19,20,21,
        20,21,22,23,24,25,
        24,25,26,27,28,29,
        28,29,30,31,32,1
    ]
    s_boxes = [
        [
            [14,4,13,1,2,15,11,8,3,10,6,12,5,9,0,7],
            [0,15,7,4,14,2,13,1,10,6,12,11,9,5,3,8],
            [4,1,14,8,13,6,2,11,15,12,9,7,3,10,5,0],
            [15,12,8,2,4,9,1,7,5,11,3,14,10,0,6,13]
        ],
        [
            [15,1,8,14,6,11,3,4,9,7,2,13,12,0,5,10],
            [3,13,4,7,15,2,8,14,12,0,1,10,6,9,11,5],
            [0,14,7,11,10,4,13,1,5,8,12,6,9,3,2,15],
            [13,8,10,1,3,15,4,2,11,6,7,12,0,5,14,9]
        ],
        [
            [10,0,9,14,6,3,15,5,1,13,12,7,11,4,2,8],
            [13,7,0,9,3,4,6,10,2,8,5,14,12,11,15,1],
            [13,6,4,9,8,15,3,0,11,1,2,12,5,10,14,7],
            [1,10,13,0,6,9,8,7,4,15,14,3,11,5,2,12]
        ],
        [
            [7,13,14,3,0,6,9,10,1,2,8,5,11,12,4,15],
            [13,8,11,5,6,15,0,3,4,7,2,12,1,10,14,9],
            [10,6,9,0,12,11,7,13,15,1,3,14,5,2,8,4],
            [3,15,0,6,10,1,13,8,9,4,5,11,12,7,2,14]
        ],
        [
            [2,12,4,1,7,10,11,6,8,5,3,15,13,0,14,9],
            [14,11,2,12,4,7,13,1,5,0,15,10,3,9,8,6],
            [4,2,1,11,10,13,7,8,15,9,12,5,6,3,0,14],
            [11,8,12,7,1,14,2,13,6,15,0,9,10,4,5,3]
        ],
        [
            [12,1,10,15,9,2,6,8,0,13,3,4,14,7,5,11],
            [10,15,4,2,7,12,9,5,6,1,13,14,0,11,3,8],
            [9,14,15,5,2,8,12,3,7,0,4,10,1,13,11,6],
            [4,3,2,12,9,5,15,10,11,14,1,7,6,0,8,13]
        ],
        [
            [4,11,2,14,15,0,8,13,3,12,9,7,5,10,6,1],
            [13,0,11,7,4,9,1,10,14,3,5,12,2,15,8,6],
            [1,4,11,13,12,3,7,14,10,15,6,8,0,5,9,2],
            [6,11,13,8,1,4,10,7,9,5,0,15,14,2,3,12]
        ],
        [
            [13,2,8,4,6,15,11,1,10,9,3,14,5,0,12,7],
            [1,15,13,8,10,3,7,4,12,5,6,11,0,14,9,2],
            [7,11,4,1,9,12,14,2,0,6,10,13,15,3,5,8],
            [2,1,14,7,4,10,8,13,15,12,9,0,3,5,6,11]
        ]
    ]
    p_table = [
        16,7,20,21,
        29,12,28,17,
        1,15,23,26,
        5,18,31,10,
        2,8,24,14,
        32,27,3,9,
        19,13,30,6,
        22,11,4,25
    ]
    
    for round in range(15, -1, -1):
        expanded = [right[i-1] for i in e_table]
        subkey = subkeys[round]
        subkey_bits = []
        for byte in subkey:
            for i in reversed(range(8)):
                subkey_bits.append((byte >> i) & 1)
        xor_result = [expanded[i] ^ subkey_bits[i] for i in range(48)]
        s_output = []
        for i in range(8):
            chunk = xor_result[i*6 : (i+1)*6]
            s_box = s_boxes[i]
            row = (chunk[0] << 1) | chunk[5]
            col = (chunk[1] << 3) | (chunk[2] << 2) | (chunk[3] << 1) | chunk[4]
            val = s_box[row][col]
            for j in reversed(range(4)):
                s_output.append((val >> j) & 1)
        p_permuted = [s_output[i-1] for i in p_table]
        new_right = [left[i] ^ p_permuted[i] for i in range(32)]
        left, right = right, new_right
    
    pre_output = right + left
    inverse_ip_table = [
        40,8,48,16,56,24,64,32,
        39,7,47,15,55,23,63,31,
        38,6,46,14,54,22,62,30,
        37,5,45,13,53,21,61,29,
        36,4,44,12,52,20,60,28,
        35,3,43,11,51,19,59,27,
        34,2,42,10,50,18,58,26,
        33,1,41,9,49,17,57,25
    ]
    final_perm = [pre_output[i-1] for i in inverse_ip_table]
    decrypted_block = 0
    for bit in final_perm:
        decrypted_block = (decrypted_block << 1) | bit
    return decrypted_block.to_bytes(8, byteorder='big')

def des_decrypt(ciphertext, key):
    if len(ciphertext) % 8 != 0:
        raise ValueError("Ciphertext length must be a multiple of 8 bytes")
    
    subkeys = generate_subkeys(key)
    plaintext = b''
    
    for i in range(0, len(ciphertext), 8):
        block = ciphertext[i:i+8]
        decrypted_block = des_decrypt_block(block, subkeys)
        plaintext += decrypted_block
    
    return pkcs7_unpad(plaintext)

# Implémentation de l'algorithme AES
s_box_aes = (
    0x63, 0x7C, 0x77, 0x7B, 0xF2, 0x6B, 0x6F, 0xC5, 0x30, 0x01, 0x67, 0x2B, 0xFE, 0xD7, 0xAB, 0x76,
    0xCA, 0x82, 0xC9, 0x7D, 0xFA, 0x59, 0x47, 0xF0, 0xAD, 0xD4, 0xA2, 0xAF, 0x9C, 0xA4, 0x72, 0xC0,
    0xB7, 0xFD, 0x93, 0x26, 0x36, 0x3F, 0xF7, 0xCC, 0x34, 0xA5, 0xE5, 0xF1, 0x71, 0xD8, 0x31, 0x15,
    0x04, 0xC7, 0x23, 0xC3, 0x18, 0x96, 0x05, 0x9A, 0x07, 0x12, 0x80, 0xE2, 0xEB, 0x27, 0xB2, 0x75,
    0x09, 0x83, 0x2C, 0x1A, 0x1B, 0x6E, 0x5A, 0xA0, 0x52, 0x3B, 0xD6, 0xB3, 0x29, 0xE3, 0x2F, 0x84,
    0x53, 0xD1, 0x00, 0xED, 0x20, 0xFC, 0xB1, 0x5B, 0x6A, 0xCB, 0xBE, 0x39, 0x4A, 0x4C, 0x58, 0xCF,
    0xD0, 0xEF, 0xAA, 0xFB, 0x43, 0x4D, 0x33, 0x85, 0x45, 0xF9, 0x02, 0x7F, 0x50, 0x3C, 0x9F, 0xA8,
    0x51, 0xA3, 0x40, 0x8F, 0x92, 0x9D, 0x38, 0xF5, 0xBC, 0xB6, 0xDA, 0x21, 0x10, 0xFF, 0xF3, 0xD2,
    0xCD, 0x0C, 0x13, 0xEC, 0x5F, 0x97, 0x44, 0x17, 0xC4, 0xA7, 0x7E, 0x3D, 0x64, 0x5D, 0x19, 0x73,
    0x60, 0x81, 0x4F, 0xDC, 0x22, 0x2A, 0x90, 0x88, 0x46, 0xEE, 0xB8, 0x14, 0xDE, 0x5E, 0x0B, 0xDB,
    0xE0, 0x32, 0x3A, 0x0A, 0x49, 0x06, 0x24, 0x5C, 0xC2, 0xD3, 0xAC, 0x62, 0x91, 0x95, 0xE4, 0x79,
    0xE7, 0xC8, 0x37, 0x6D, 0x8D, 0xD5, 0x4E, 0xA9, 0x6C, 0x56, 0xF4, 0xEA, 0x65, 0x7A, 0xAE, 0x08,
    0xBA, 0x78, 0x25, 0x2E, 0x1C, 0xA6, 0xB4, 0xC6, 0xE8, 0xDD, 0x74, 0x1F, 0x4B, 0xBD, 0x8B, 0x8A,
    0x70, 0x3E, 0xB5, 0x66, 0x48, 0x03, 0xF6, 0x0E, 0x61, 0x35, 0x57, 0xB9, 0x86, 0xC1, 0x1D, 0x9E,
    0xE1, 0xF8, 0x98, 0x11, 0x69, 0xD9, 0x8E, 0x94, 0x9B, 0x1E, 0x87, 0xE9, 0xCE, 0x55, 0x28, 0xDF,
    0x8C, 0xA1, 0x89, 0x0D, 0xBF, 0xE6, 0x42, 0x68, 0x41, 0x99, 0x2D, 0x0F, 0xB0, 0x54, 0xBB, 0x16
)

inv_s_box_aes = (
    0x52, 0x09, 0x6A, 0xD5, 0x30, 0x36, 0xA5, 0x38, 0xBF, 0x40, 0xA3, 0x9E, 0x81, 0xF3, 0xD7, 0xFB,
    0x7C, 0xE3, 0x39, 0x82, 0x9B, 0x2F, 0xFF, 0x87, 0x34, 0x8E, 0x43, 0x44, 0xC4, 0xDE, 0xE9, 0xCB,
    0x54, 0x7B, 0x94, 0x32, 0xA6, 0xC2, 0x23, 0x3D, 0xEE, 0x4C, 0x95, 0x0B, 0x42, 0xFA, 0xC3, 0x4E,
    0x08, 0x2E, 0xA1, 0x66, 0x28, 0xD9, 0x24, 0xB2, 0x76, 0x5B, 0xA2, 0x49, 0x6D, 0x8B, 0xD1, 0x25,
    0x72, 0xF8, 0xF6, 0x64, 0x86, 0x68, 0x98, 0x16, 0xD4, 0xA4, 0x5C, 0xCC, 0x5D, 0x65, 0xB6, 0x92,
    0x6C, 0x70, 0x48, 0x50, 0xFD, 0xED, 0xB9, 0xDA, 0x5E, 0x15, 0x46, 0x57, 0xA7, 0x8D, 0x9D, 0x84,
    0x90, 0xD8, 0xAB, 0x00, 0x8C, 0xBC, 0xD3, 0x0A, 0xF7, 0xE4, 0x58, 0x05, 0xB8, 0xB3, 0x45, 0x06,
    0xD0, 0x2C, 0x1E, 0x8F, 0xCA, 0x3F, 0x0F, 0x02, 0xC1, 0xAF, 0xBD, 0x03, 0x01, 0x13, 0x8A, 0x6B,
    0x3A, 0x91, 0x11, 0x41, 0x4F, 0x67, 0xDC, 0xEA, 0x97, 0xF2, 0xCF, 0xCE, 0xF0, 0xB4, 0xE6, 0x73,
    0x96, 0xAC, 0x74, 0x22, 0xE7, 0xAD, 0x35, 0x85, 0xE2, 0xF9, 0x37, 0xE8, 0x1C, 0x75, 0xDF, 0x6E,
    0x47, 0xF1, 0x1A, 0x71, 0x1D, 0x29, 0xC5, 0x89, 0x6F, 0xB7, 0x62, 0x0E, 0xAA, 0x18, 0xBE, 0x1B,
    0xFC, 0x56, 0x3E, 0x4B, 0xC6, 0xD2, 0x79, 0x20, 0x9A, 0xDB, 0xC0, 0xFE, 0x78, 0xCD, 0x5A, 0xF4,
    0x1F, 0xDD, 0xA8, 0x33, 0x88, 0x07, 0xC7, 0x31, 0xB1, 0x12, 0x10, 0x59, 0x27, 0x80, 0xEC, 0x5F,
    0x60, 0x51, 0x7F, 0xA9, 0x19, 0xB5, 0x4A, 0x0D, 0x2D, 0xE5, 0x7A, 0x9F, 0x93, 0xC9, 0x9C, 0xEF,
    0xA0, 0xE0, 0x3B, 0x4D, 0xAE, 0x2A, 0xF5, 0xB0, 0xC8, 0xEB, 0xBB, 0x3C, 0x83, 0x53, 0x99, 0x61,
    0x17, 0x2B, 0x04, 0x7E, 0xBA, 0x77, 0xD6, 0x26, 0xE1, 0x69, 0x14, 0x63, 0x55, 0x21, 0x0C, 0x7D
)

rcon_aes = (
    0x00, 0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40,
    0x80, 0x1B, 0x36, 0x6C, 0xD8, 0xAB, 0x4D, 0x9A,
    0x2F, 0x5E, 0xBC, 0x63, 0xC6, 0x97, 0x35, 0x6A,
    0xD4, 0xB3, 0x7D, 0xFA, 0xEF, 0xC5, 0x91, 0x39,
)

def sub_bytes_aes(state):
    for i in range(4):
        for j in range(4):
            state[i][j] = s_box_aes[state[i][j]]
    return state

def inv_sub_bytes_aes(state):
    for i in range(4):
        for j in range(4):
            state[i][j] = inv_s_box_aes[state[i][j]]
    return state

def shift_rows_aes(state):
    state[1] = state[1][1:] + state[1][:1]
    state[2] = state[2][2:] + state[2][:2]
    state[3] = state[3][3:] + state[3][:3]
    return state

def inv_shift_rows_aes(state):
    state[1] = state[1][-1:] + state[1][:-1]
    state[2] = state[2][-2:] + state[2][:-2]
    state[3] = state[3][-3:] + state[3][:-3]
    return state

def mix_columns_aes(state):
    for i in range(4):
        s0 = state[0][i]
        s1 = state[1][i]
        s2 = state[2][i]
        s3 = state[3][i]
        
        state[0][i] = (gmul_aes(0x02, s0) ^ gmul_aes(0x03, s1) ^ s2 ^ s3)
        state[1][i] = (s0 ^ gmul_aes(0x02, s1) ^ gmul_aes(0x03, s2) ^ s3)
        state[2][i] = (s0 ^ s1 ^ gmul_aes(0x02, s2) ^ gmul_aes(0x03, s3))
        state[3][i] = (gmul_aes(0x03, s0) ^ s1 ^ s2 ^ gmul_aes(0x02, s3))
    return state

def inv_mix_columns_aes(state):
    for i in range(4):
        s0 = state[0][i]
        s1 = state[1][i]
        s2 = state[2][i]
        s3 = state[3][i]
        
        state[0][i] = (gmul_aes(0x0E, s0) ^ gmul_aes(0x0B, s1) ^ gmul_aes(0x0D, s2) ^ gmul_aes(0x09, s3))
        state[1][i] = (gmul_aes(0x09, s0) ^ gmul_aes(0x0E, s1) ^ gmul_aes(0x0B, s2) ^ gmul_aes(0x0D, s3))
        state[2][i] = (gmul_aes(0x0D, s0) ^ gmul_aes(0x09, s1) ^ gmul_aes(0x0E, s2) ^ gmul_aes(0x0B, s3))
        state[3][i] = (gmul_aes(0x0B, s0) ^ gmul_aes(0x0D, s1) ^ gmul_aes(0x09, s2) ^ gmul_aes(0x0E, s3))
    return state

def gmul_aes(a, b):
    p = 0
    for _ in range(8):
        if b & 1:
            p ^= a
        a <<= 1
        if a & 0x100:
            a ^= 0x11B
        b >>= 1
    return p

def expand_key_aes(key):
    key_size = 16
    expanded_key_size = 176  
    expanded_key = [0] * expanded_key_size
    
    for i in range(key_size):
        expanded_key[i] = key[i]
    
    bytes_generated = key_size
    rcon_iteration = 1
    
    while bytes_generated < expanded_key_size:
        temp = expanded_key[bytes_generated-4:bytes_generated]
        
        if bytes_generated % key_size == 0:
            temp = temp[1:] + temp[:1]
            temp = [s_box_aes[b] for b in temp]
            temp[0] ^= rcon_aes[rcon_iteration]
            rcon_iteration += 1
        
        for i in range(4):
            expanded_key[bytes_generated] = expanded_key[bytes_generated - key_size] ^ temp[i]
            bytes_generated += 1
    
    return expanded_key

def add_round_key_aes(state, round_key):
    for i in range(4):
        for j in range(4):
            state[i][j] ^= round_key[i + 4 * j]
    return state

def aes_encrypt(plaintext, key):
    state = [[0 for _ in range(4)] for _ in range(4)]
    for i in range(4):
        for j in range(4):
            state[j][i] = plaintext[i * 4 + j]
    
    expanded_key = expand_key_aes(key)
    
    state = add_round_key_aes(state, expanded_key[:16])
    
    for round in range(1, 10):
        state = sub_bytes_aes(state)
        state = shift_rows_aes(state)
        state = mix_columns_aes(state)
        state = add_round_key_aes(state, expanded_key[round*16:(round+1)*16])
    
    state = sub_bytes_aes(state)
    state = shift_rows_aes(state)
    state = add_round_key_aes(state, expanded_key[10*16:])
    
    ciphertext = [0] * 16
    for i in range(4):
        for j in range(4):
            ciphertext[i * 4 + j] = state[j][i]
    
    return ciphertext

def aes_decrypt(ciphertext, key):
    state = [[0 for _ in range(4)] for _ in range(4)]
    for i in range(4):
        for j in range(4):
            state[j][i] = ciphertext[i * 4 + j]
    
    expanded_key = expand_key_aes(key)
    
    state = add_round_key_aes(state, expanded_key[10*16:])
    
    for round in range(9, 0, -1):
        state = inv_shift_rows_aes(state)
        state = inv_sub_bytes_aes(state)
        state = add_round_key_aes(state, expanded_key[round*16:(round+1)*16])
        state = inv_mix_columns_aes(state)
    
    state = inv_shift_rows_aes(state)
    state = inv_sub_bytes_aes(state)
    state = add_round_key_aes(state, expanded_key[:16])
    
    plaintext = [0] * 16
    for i in range(4):
        for j in range(4):
            plaintext[i * 4 + j] = state[j][i]
    
    return plaintext

def text_to_bytes(text):
    bytes_list = list(text.encode('utf-8'))
    padding = 16 - (len(bytes_list) % 16)
    bytes_list += [padding] * padding
    return bytes_list

def bytes_to_text(bytes_list):
    padding = bytes_list[-1]
    if padding <= 16:
        bytes_list = bytes_list[:-padding]
    return bytes(bytes_list).decode('utf-8', errors='ignore')

def hex_to_bytes(hex_str):
    return [int(hex_str[i:i+2], 16) for i in range(0, len(hex_str), 2)]

def bytes_to_hex(bytes_list):
    return ''.join(f'{b:02x}' for b in bytes_list)

# Implémentation de l'algorithme RSA
def is_prime(n, k=5):
    """Test de primalité de Miller-Rabin (probabiliste)"""
    if n <= 1:
        return False
    elif n <= 3:
        return True
    elif n % 2 == 0:
        return False
    
    # Écrire n-1 sous la forme d * 2^s
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    
    # Tester k fois
    for _ in range(k):
        a = random.randint(2, n - 2)
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for __ in range(s - 1):
            x = pow(x, 2, n)
            if x == n - 1:
                break
        else:
            return False
    return True

def generate_prime(bits):
    """Générer un nombre premier de taille `bits` bits"""
    while True:
        p = random.getrandbits(bits)
        p |= (1 << bits - 1) | 1  # Assurer que le nombre est impair et a `bits` bits
        if is_prime(p):
            return p

def extended_gcd(a, b):
    """Algorithme d'Euclide étendu pour trouver l'inverse modulaire"""
    if a == 0:
        return (b, 0, 1)
    else:
        g, y, x = extended_gcd(b % a, a)
        return (g, x - (b // a) * y, y)

def mod_inverse(a, m):
    """Trouver l'inverse modulaire de a modulo m"""
    g, x, y = extended_gcd(a, m)
    if g != 1:
        raise Exception("Pas d'inverse modulaire")
    else:
        return x % m

def generate_keys(bits=1024):
    """Générer une paire de clés RSA (publique et privée)"""
    p = generate_prime(bits // 2)
    q = generate_prime(bits // 2)
    while q == p:
        q = generate_prime(bits // 2)
    
    n = p * q
    phi = (p - 1) * (q - 1)
    
    # Choisir e (souvent 65537)
    e = 65537
    while math.gcd(e, phi) != 1:
        e += 2
    
    d = mod_inverse(e, phi)
    
    # Clé publique: (e, n), Clé privée: (d, n)
    return (e, n), (d, n)

def rsa_encrypt(message, public_key):
    """Chiffrer un message avec la clé publique RSA"""
    e, n = public_key
    if isinstance(message, str):
        message = message.encode()
    if isinstance(message, bytes):
        message = int.from_bytes(message, byteorder='big')
    if message >= n:
        raise ValueError("Message trop long pour la taille de la clé")
    cipher = pow(message, e, n)
    return cipher

def rsa_decrypt(cipher, private_key):
    """Déchiffrer un message avec la clé privée RSA"""
    d, n = private_key
    message = pow(cipher, d, n)
    return message.to_bytes((message.bit_length() + 7) // 8, byteorder='big').decode()

# Implémentation du Carré de Polybe
def create_polybius_square(key=None):
    """
    Crée un carré de Polybe 5x5 avec ou sans clé.
    La lettre J est remplacée par I.
    """
    alphabet = "ABCDEFGHIKLMNOPQRSTUVWXYZ" 
    square = []

    if key:
        key = "".join(sorted(set(key.upper().replace("J", "I")), key=key.upper().index))
        for char in key + alphabet:
            if char not in square and char != 'J':
                square.append(char)
    else:
        square = list(alphabet)

    polybius_square = [square[i:i+5] for i in range(0, 25, 5)]
    return polybius_square

def encrypt_polybe(message, key=None):
    """
    Chiffre un message en utilisant le carré de Polybe.
    Traite le texte par paires tout en respectant les espaces.
    Remplace 'J' par 'I'.
    """
    polybius_square = create_polybius_square(key)
    encrypted_message = []

    message = message.upper().replace("J", "I")

    words = message.split()
    for word in words:
        encrypted_word = ""
       
        pairs = [word[i:i+2] for i in range(0, len(word), 2)]
        for pair in pairs:
            for char in pair:
                if char.isalpha():  
                    for row_idx, row in enumerate(polybius_square):
                        if char in row:
                            col_idx = row.index(char)
                            
                            encrypted_word += f"{row_idx + 1}{col_idx + 1}"
                            break
        encrypted_message.append(encrypted_word)

    return " ".join(encrypted_message)

def decrypt_polybe(encrypted_message, key=None):
    """
    Déchiffre un message chiffré en utilisant le carré de Polybe.
    Gère l'ambiguïté entre 'I' et 'J'.
    Respecte les espaces dans le message chiffré.
    """
    polybius_square = create_polybius_square(key)
    decrypted_message = []

    words = encrypted_message.strip().split()
    for word in words:
        decrypted_word = ""
        
        pairs = [word[i:i+2] for i in range(0, len(word), 2)]
        for pair in pairs:
            if len(pair) == 2 and pair.isdigit():
                row_idx = int(pair[0]) - 1
                col_idx = int(pair[1]) - 1
                
                letter = polybius_square[row_idx][col_idx]
              
                if letter == "I":
                    # Demander à l'utilisateur de choisir entre I et J
                    choice = messagebox.askyesno("Choix de lettre", "Voulez-vous utiliser 'J' au lieu de 'I' ?")
                    letter = "J" if choice else "I"
                decrypted_word += letter
        decrypted_message.append(decrypted_word)

    return " ".join(decrypted_message)

# Interface graphique
class CryptoApp(tb.Window):
    def __init__(self):
        super().__init__(themename="cyborg")
        self.title("CryptoSécurité Pro")
        self.geometry("1200x800")
        self.minsize(900, 700)
        
        # Polices personnalisées
        self.title_font = font.Font(family="Segoe UI", size=24, weight="bold")
        self.subtitle_font = font.Font(family="Segoe UI", size=16)
        self.heading_font = font.Font(family="Segoe UI", size=18, weight="bold")
        self.normal_font = font.Font(family="Segoe UI", size=12)
        self.small_font = font.Font(family="Segoe UI", size=10)
        
        # Configuration des styles personnalisés
        self.configure_custom_styles()
        
        # Création du conteneur principal
        self.container = ttk.Frame(self)
        self.container.pack(fill="both", expand=True)
        
        # Dictionnaire pour stocker les pages
        self.frames = {}
        
        # Création des pages
        for F in (ModernWelcomePage, ModernDashboardPage):
            frame = F(self.container, self)
            self.frames[F] = frame
            frame.grid(row=0, column=0, sticky="nsew")
        
        # Configuration du grid pour que le conteneur s'adapte
        self.container.grid_rowconfigure(0, weight=1)
        self.container.grid_columnconfigure(0, weight=1)
        
        # Afficher la page d'accueil au démarrage
        self.show_frame(ModernWelcomePage)

    def configure_custom_styles(self):
        """Configure les styles personnalisés pour l'application"""
        style = ttk.Style()
        
        # Style pour les boutons principaux
        style.configure(
            "Accent.TButton",
            font=("Segoe UI", 12, "bold"),
            background="#4a6bff",  # Bleu moderne
            foreground="white",
            borderwidth=0,
            relief="flat",
            padding=10
        )
        style.map(
            "Accent.TButton",
            background=[("active", "#3a56c5"), ("!active", "#4a6bff")],
            foreground=[("active", "white"), ("!active", "white")]
        )
        
        # Style pour les boutons secondaires
        style.configure(
            "Secondary.TButton",
            font=("Segoe UI", 11),
            background="#2a2a4a",  # Bleu foncé
            foreground="#cccccc",
            borderwidth=0,
            relief="flat",
            padding=8
        )
        style.map(
            "Secondary.TButton",
            background=[("active", "#333366"), ("!active", "#2a2a4a")],
            foreground=[("active", "white"), ("!active", "#cccccc")]
        )
        
        # Style pour les boutons de lien
        style.configure(
            "Link.TButton",
            font=("Segoe UI", 11),
            background="#121212",  # Remplace "transparent" par une couleur foncée
            foreground="#4a6bff",
            borderwidth=0,
            relief="flat",
            padding=5
        )
        style.map(
            "Link.TButton",
            foreground=[("active", "#3a56c5"), ("!active", "#4a6bff")]
        )
        
        # Style pour les cartes
        style.configure(
            "Card.TFrame",
            background="#2a2a4a",
            relief="flat",
            borderwidth=0
        )
        
        # Style pour le fond sombre
        style.configure(
            "Dark.TFrame",
            background="#121212"
        )
        
        # Style pour les zones de texte
        style.configure(
            "Text.TFrame",
            background="#2a2a4a",
            relief="flat",
            borderwidth=0
        )
        
        # Style pour les labels
        style.configure(
            "Title.TLabel",
            font=("Segoe UI", 24, "bold"),
            foreground="#4a6bff",
            background="#121212"
        )
        
        style.configure(
            "Subtitle.TLabel",
            font=("Segoe UI", 16),
            foreground="#cccccc",
            background="#121212"
        )
        
        style.configure(
            "Normal.TLabel",
            font=("Segoe UI", 12),
            foreground="white",
            background="#121212"
        )
    
    def show_frame(self, cont):
        """Affiche la page spécifiée"""
        frame = self.frames[cont]
        frame.tkraise()

class ModernWelcomePage(ttk.Frame):
    def __init__(self, parent, controller):
        super().__init__(parent)
        self.controller = controller
        
        # Création du conteneur principal avec un fond sombre
        main_frame = ttk.Frame(self)
        main_frame.pack(fill="both", expand=True)
        
        # Création d'un canvas pour le fond animé
        self.canvas = tk.Canvas(main_frame, bg="#121212", highlightthickness=0)
        self.canvas.pack(fill="both", expand=True)
        
        # Génération du fond animé
        self.generate_background()
        
        # Conteneur pour le contenu
        content_frame = ttk.Frame(self.canvas, style="TFrame")
        content_window = self.canvas.create_window(600, 400, window=content_frame, anchor="center")
        
        # Ajustement du contenu lors du redimensionnement
        def on_resize(event):
            self.canvas.coords(content_window, event.width/2, event.height/2)
            self.generate_background()
        
        self.canvas.bind("<Configure>", on_resize)
        
        # Création d'un cadre pour le contenu principal
        card_frame = ttk.Frame(content_frame, style="Card.TFrame")
        card_frame.pack(padx=40, pady=40, fill="both", expand=True)
        
        # En-tête
        header_frame = ttk.Frame(card_frame)
        header_frame.pack(fill="x", pady=(30, 20))
        
        # Logo et titre
        logo_frame = ttk.Frame(header_frame)
        logo_frame.pack(anchor="center")
        
        # Création d'un logo simple
        logo_canvas = tk.Canvas(logo_frame, width=80, height=80, bg="#121212", highlightthickness=0)
        logo_canvas.pack(side="left", padx=(0, 15))
        
        # Dessin du logo (un cadenas stylisé)
        logo_canvas.create_oval(20, 15, 60, 55, outline="#00bcd4", width=3)
        logo_canvas.create_rectangle(25, 35, 55, 65, fill="#121212", outline="#121212")
        logo_canvas.create_rectangle(30, 45, 50, 75, fill="#00bcd4", outline="#00bcd4")
        logo_canvas.create_line(40, 55, 40, 65, fill="white", width=2)
        
        title_frame = ttk.Frame(logo_frame)
        title_frame.pack(side="left")
        
        title = ttk.Label(title_frame, text="CryptoSécurité", font=controller.title_font, foreground="#00bcd4")
        title.pack(anchor="w")
        
        subtitle = ttk.Label(title_frame, text="Protection de données avancée", font=controller.subtitle_font)
        subtitle.pack(anchor="w")
        
        # Séparateur
        separator = ttk.Separator(card_frame, orient="horizontal")
        separator.pack(fill="x", padx=30, pady=10)
        
        # Contenu principal
        content_container = ttk.Frame(card_frame)
        content_container.pack(fill="both", expand=True, padx=30, pady=20)
        
        # Colonne de gauche - Texte d'introduction
        left_column = ttk.Frame(content_container)
        left_column.pack(side="left", fill="both", expand=True, padx=(0, 15))
        
        intro_title = ttk.Label(left_column, text="Sécurisez vos communications", font=controller.heading_font)
        intro_title.pack(anchor="w", pady=(0, 10))
        
        intro_text = """
        Bienvenue dans notre application de cryptographie de pointe. 
        
        Explorez et utilisez différentes méthodes de chiffrement pour protéger vos données sensibles contre les accès non autorisés.
        
        Notre suite d'outils comprend des algorithmes classiques et modernes, offrant différents niveaux de sécurité pour répondre à vos besoins.
        """
        
        intro_label = ttk.Label(left_column, text=intro_text, wraplength=400, justify="left", font=controller.normal_font)
        intro_label.pack(anchor="w", pady=10)
        
        # Colonne de droite - Fonctionnalités
        right_column = ttk.Frame(content_container)
        right_column.pack(side="right", fill="both", expand=True, padx=(15, 0))
        
        features_title = ttk.Label(right_column, text="Fonctionnalités", font=controller.heading_font)
        features_title.pack(anchor="w", pady=(0, 10))
        
        # Création de cartes pour les fonctionnalités
        features = [
            {
                "title": "Cryptographie Classique",
                "desc": "Vigenère, Carré de Polybe et autres méthodes traditionnelles",
                "icon": "🔐"
            },
            {
                "title": "Cryptographie Moderne",
                "desc": "AES, RSA, DES et autres algorithmes avancés",
                "icon": "🛡️"
            },
            {
                "title": "Interface Intuitive",
                "desc": "Facile à utiliser avec des résultats en temps réel",
                "icon": "💻"
            }
        ]
        
        for feature in features:
            feature_card = ttk.Frame(right_column, style="Card.TFrame")
            feature_card.pack(fill="x", pady=5)
            
            icon_label = ttk.Label(feature_card, text=feature["icon"], font=font.Font(size=24))
            icon_label.pack(side="left", padx=15, pady=10)
            
            feature_info = ttk.Frame(feature_card)
            feature_info.pack(side="left", fill="both", expand=True, padx=(0, 10), pady=10)
            
            feature_title = ttk.Label(feature_info, text=feature["title"], font=font.Font(family="Segoe UI", size=12, weight="bold"))
            feature_title.pack(anchor="w")
            
            feature_desc = ttk.Label(feature_info, text=feature["desc"], wraplength=300)
            feature_desc.pack(anchor="w")
        
        # Bouton pour commencer
        button_frame = ttk.Frame(card_frame)
        button_frame.pack(fill="x", pady=20)
        
        start_button = ttk.Button(
            button_frame,
            text="Commencer",
            command=lambda: controller.show_frame(ModernDashboardPage),
            style="Accent.TButton",
            width=20
        )
        start_button.pack(pady=10)
        
        # Pied de page
        footer_frame = ttk.Frame(card_frame)
        footer_frame.pack(fill="x", pady=10)
        
        current_year = datetime.now().year
        footer_text = ttk.Label(footer_frame, text=f"© {current_year} - Projet Travaux Pratiques : Sécurité Informatique", font=controller.small_font)
        footer_text.pack(side="right")
    
    def generate_background(self):
        """Génère un fond animé avec des motifs de cryptographie"""
        self.canvas.delete("background")
        width = self.canvas.winfo_width()
        height = self.canvas.winfo_height()
        
        if width <= 1 or height <= 1:
            return
        
        # Dessiner des motifs de cryptographie en arrière-plan
        for _ in range(50):
            x = random.randint(0, width)
            y = random.randint(0, height)
            size = random.randint(2, 5)
            opacity = random.randint(10, 40) / 100
            color = self.get_random_color(opacity)
            
            if random.choice([True, False]):
                # Dessiner un 0 ou un 1 (binaire)
                text = random.choice(["0", "1"])
                self.canvas.create_text(x, y, text=text, fill=color, tags="background")
            else:
                # Dessiner un symbole de cryptographie
                symbol = random.choice(["#", "@", "*", "&", "%", "$", "+", "=", "?"])
                self.canvas.create_text(x, y, text=symbol, fill=color, tags="background")
        
        # Dessiner quelques lignes connectant les éléments
        for _ in range(15):
            x1 = random.randint(0, width)
            y1 = random.randint(0, height)
            x2 = x1 + random.randint(-100, 100)
            y2 = y1 + random.randint(-100, 100)
            opacity = random.randint(5, 20) / 100
            color = self.get_random_color(opacity)
            self.canvas.create_line(x1, y1, x2, y2, fill=color, width=1, tags="background")
    
    def get_random_color(self, opacity=1.0):
        """Génère une couleur aléatoire avec une opacité donnée"""
        r = random.randint(0, 255)
        g = random.randint(0, 255)
        b = random.randint(0, 255)
        return f"#{r:02x}{g:02x}{b:02x}"

class ModernDashboardPage(ttk.Frame):
    def __init__(self, parent, controller):
        super().__init__(parent)
        self.controller = controller
        
        # Création du conteneur principal avec animation de fond
        main_frame = ttk.Frame(self, style="Dark.TFrame")
        main_frame.pack(fill="both", expand=True)
        
        # Canvas pour l'animation de fond
        self.canvas = tk.Canvas(main_frame, bg="#121212", highlightthickness=0)
        self.canvas.pack(fill="both", expand=True)
        
        # Animation de fond
        self.particles = []
        self.create_background_animation()
        
        # Conteneur pour le contenu
        content_frame = ttk.Frame(self.canvas, style="Card.TFrame")
        content_window = self.canvas.create_window(600, 400, window=content_frame, anchor="center")
        
        def on_resize(event):
            self.canvas.coords(content_window, event.width/2, event.height/2)
            self.canvas.configure(width=event.width, height=event.height)
        self.canvas.bind("<Configure>", on_resize)
        
        # En-tête
        header_frame = ttk.Frame(content_frame)
        header_frame.pack(fill="x", pady=(20, 10))
        title = ttk.Label(
            header_frame, 
            text="Tableau de Bord",
            font=controller.heading_font,
            foreground="#4a6bff"
        )
        title.pack(anchor="center")
        
        # Description
        desc = ttk.Label(content_frame, text="Chiffrez et déchiffrez vos messages en toute sécurité.", font=controller.normal_font, foreground="#cccccc")
        desc.pack(pady=(0, 10))
        
        # Zone de configuration (clé + algo)
        config_frame = ttk.Frame(content_frame, style="Card.TFrame")
        config_frame.pack(fill="x", padx=20, pady=(0, 10))
        
        # Clé classique
        self.key_label = ttk.Label(config_frame, text="Clé :", font=controller.normal_font, foreground="#cccccc")
        self.key_label.grid(row=0, column=0, sticky="e", padx=5, pady=5)
        self.key_entry = ttk.Entry(config_frame, font=controller.normal_font, width=20)
        self.key_entry.grid(row=0, column=1, sticky="w", padx=5, pady=5)
        self.key_entry.insert(0, "CLE")
        
        # Clés RSA (cachées par défaut)
        self.pubkey_label = ttk.Label(config_frame, text="Clé publique :", font=controller.normal_font, foreground="#cccccc")
        self.pubkey_entry = ttk.Entry(config_frame, font=controller.normal_font, width=20)
        self.privkey_label = ttk.Label(config_frame, text="Clé privée :", font=controller.normal_font, foreground="#cccccc")
        self.privkey_entry = ttk.Entry(config_frame, font=controller.normal_font, width=20)
        
        ttk.Label(config_frame, text="Algorithme :", font=controller.normal_font, foreground="#cccccc").grid(row=0, column=2, sticky="e", padx=5, pady=5)
        self.algo_var = tk.StringVar(value="Vigenère")
        self.algo_menu = ttk.Combobox(config_frame, textvariable=self.algo_var, font=controller.normal_font, state="readonly", width=20)
        self.algo_menu['values'] = ("Vigenère", "DES", "AES", "RSA", "Carré de Polybe","SHA-256")
        self.algo_menu.grid(row=0, column=3, sticky="w", padx=5, pady=5)
        self.algo_menu.bind("<<ComboboxSelected>>", self.on_algo_change)

        
        # Zone de description de l'algorithme
        self.algo_desc = tk.Text(content_frame, height=2, width=70, font=controller.small_font, bg="#23233a", fg="#00bcd4", relief="flat", borderwidth=0, wrap="word")
        self.algo_desc.pack(fill="x", padx=30, pady=(0, 10))
        self.algo_desc.insert("1.0", self.get_algo_description("Vigenère"))
        self.algo_desc.config(state="disabled")
        
        # Zone de texte à chiffrer
        input_label = ttk.Label(content_frame, text="Texte à chiffrer/déchiffrer :", font=controller.normal_font, foreground="#cccccc")
        input_label.pack(anchor="w", padx=30, pady=(10, 0))
        self.input_text = tk.Text(
            content_frame,
            height=6, 
            width=70,
            font=controller.normal_font,
            bg="#2a2a4a",
            fg="white",
            insertbackground="white",
            relief="flat",
            borderwidth=0
        )
        self.input_text.pack(fill="x", padx=30, pady=5)
        
        # Zone de résultat
        output_label = ttk.Label(content_frame, text="Résultat :", font=controller.normal_font, foreground="#cccccc")
        output_label.pack(anchor="w", padx=30, pady=(10, 0))
        self.output_text = tk.Text(
            content_frame,
            height=6, 
            width=70,
            font=controller.normal_font,
            bg="#2a2a4a",
            fg="white",
            insertbackground="white",
            relief="flat",
            borderwidth=0,
            state="disabled"
        )
        self.output_text.pack(fill="x", padx=30, pady=5)
        
        # Panneau de boutons (grands, contrastés, centrés)
        button_frame = ttk.Frame(content_frame)
        button_frame.pack(pady=30)
        
        encrypt_button = RoundedButton(
            button_frame,
            text="Chiffrer",
            command=self.encrypt_text,
            style="Accent.TButton",
            width=180, height=50
        )
        encrypt_button.grid(row=0, column=0, padx=30, ipadx=20, ipady=10)
        
        decrypt_button = RoundedButton(
            button_frame,
            text="Déchiffrer",
            command=self.decrypt_text,
            style="Accent.TButton",
            width=180, height=50
        )
        decrypt_button.grid(row=0, column=1, padx=30, ipadx=20, ipady=10)
        
        delete_button = RoundedButton(
            button_frame,
            text="Supprimer",
            command=self.clear_text,
            style="Secondary.TButton",
            width=180, height=50
        )
        delete_button.grid(row=0, column=2, padx=30, ipadx=20, ipady=10)
        
        # Bouton Retour
        back_button = RoundedButton(
            content_frame,
            text="Retour",
            command=lambda: controller.show_frame(ModernWelcomePage),
            style="Link.TButton"
        )
        back_button.pack(side="bottom", pady=20)

    
    def on_algo_change(self, event=None):
        self.update_algo_description()
        self.update_key_fields()

    def get_algo_description(self, algo):
        if algo == "Vigenère":
            return "Le chiffrement de Vigenère est un chiffrement polyalphabétique utilisant une clé composée de lettres."
        elif algo == "DES":
            return "DES (Data Encryption Standard) est un algorithme de chiffrement symétrique par blocs, standardisé dans les années 1970."
        elif algo == "AES":
            return "AES (Advanced Encryption Standard) est un algorithme de chiffrement symétrique moderne, très utilisé pour la sécurité des données."
        elif algo == "RSA":
            return "RSA est un algorithme de chiffrement asymétrique basé sur la factorisation de grands nombres premiers."
        elif algo == "Carré de Polybe":
            return "Le carré de Polybe est un chiffrement par substitution utilisant une grille de 5x5 pour coder les lettres."
        elif algo == "SHA-256":
            return "SHA-256 est une fonction de hachage cryptographique produisant une empreinte unique de 256 bits (64 caractères hexadécimaux)."
        else:
            return "Sélectionnez un algorithme pour voir sa description."

    def update_algo_description(self, event=None):
        algo = self.algo_var.get()
        self.algo_desc.config(state="normal")
        self.algo_desc.delete("1.0", "end")
        self.algo_desc.insert("1.0", self.get_algo_description(algo))
        self.algo_desc.config(state="disabled")

    def update_key_fields(self, event=None):
        algo = self.algo_var.get()
        if algo == "RSA":
            self.key_label.grid_remove()
            self.key_entry.grid_remove()
            self.pubkey_label.grid(row=0, column=0, sticky="e", padx=5, pady=5)
            self.pubkey_entry.grid(row=0, column=1, sticky="w", padx=5, pady=5)
            self.privkey_label.grid(row=1, column=0, sticky="e", padx=5, pady=5)
            self.privkey_entry.grid(row=1, column=1, sticky="w", padx=5, pady=5)
        else:
            self.pubkey_label.grid_remove()
            self.pubkey_entry.grid_remove()
            self.privkey_label.grid_remove()
            self.privkey_entry.grid_remove()
            self.key_label.grid(row=0, column=0, sticky="e", padx=5, pady=5)
            self.key_entry.grid(row=0, column=1, sticky="w", padx=5, pady=5)

    def encrypt_text(self):
        text = self.input_text.get("1.0", "end-1c")
        algo = self.algo_var.get()
        
        if not text:
            messagebox.showwarning("Attention", "Veuillez entrer du texte à chiffrer")
            return
            
        if algo == "RSA":
            pubkey = self.pubkey_entry.get()
            if not pubkey:
                messagebox.showwarning("Clé publique", "Veuillez entrer la clé publique sous la forme e,n")
                return
            try:
                e_str, n_str = pubkey.replace(' ', '').split(',')
                e = int(e_str)
                n = int(n_str)
                cipher = rsa_encrypt(text, (e, n))
                encrypted = str(cipher)
            except Exception as e:
                messagebox.showwarning("Erreur RSA", f"Erreur lors du chiffrement RSA : {e}")
                return
        else:
            key = self.key_entry.get()
            if not key and algo != "Carré de Polybe":  # Ajout de la condition pour exclure le carré de Polybe
                messagebox.showwarning("Attention", "Veuillez entrer une clé")
                return
                
            if algo == "Vigenère":
                encrypted = chiffrer_vigenere(text, key)
            elif algo == "DES":
                if len(key) != 16:
                    messagebox.showwarning("Clé DES", "La clé DES doit contenir exactement 16 caractères hexadécimaux.")
                    return
                try:
                    key_bytes = bytes.fromhex(key)
                except Exception:
                    messagebox.showwarning("Clé DES", "La clé DES doit être en hexadécimal.")
                    return
                try:
                    plaintext_bytes = text.encode('utf-8')
                    ciphertext = des_encrypt(plaintext_bytes, key_bytes)
                    encrypted = ciphertext.hex()
                except Exception as e:
                    messagebox.showwarning("Erreur DES", f"Erreur lors du chiffrement DES : {e}")
                    return
            elif algo == "AES":
                if len(key) != 16:
                    messagebox.showwarning("Clé AES", "La clé AES doit contenir exactement 16 caractères.")
                    return
                plain_bytes = text_to_bytes(text)
                key_bytes = [ord(c) for c in key]
                cipher_bytes = []
                for i in range(0, len(plain_bytes), 16):
                    block = plain_bytes[i:i+16]
                    cipher_bytes += aes_encrypt(block, key_bytes)
                encrypted = bytes_to_hex(cipher_bytes)
            elif algo == "Carré de Polybe":
                if key:  # Si une clé est fournie, l'utiliser
                    encrypted = encrypt_polybe(text, key)
                else:  # Sinon, utiliser le carré standard
                    encrypted = encrypt_polybe(text)
            elif algo == "SHA-256":
                result = sha256_custom(text)
                encrypted = result

            else:
                encrypted = text
                
        self.output_text.config(state="normal")
        self.output_text.delete("1.0", "end")
        self.output_text.insert("1.0", encrypted)
        self.output_text.config(state="disabled")

    def decrypt_text(self):
        text = self.input_text.get("1.0", "end-1c")
        algo = self.algo_var.get()
        
        if not text:
            messagebox.showwarning("Attention", "Veuillez entrer du texte à déchiffrer")
            return
            
        if algo == "RSA":
            privkey = self.privkey_entry.get()
            if not privkey:
                messagebox.showwarning("Clé privée", "Veuillez entrer la clé privée sous la forme d,n")
                return
            try:
                d_str, n_str = privkey.replace(' ', '').split(',')
                d = int(d_str)
                n = int(n_str)
                cipher = int(text)
                decrypted = rsa_decrypt(cipher, (d, n))
            except Exception as e:
                messagebox.showwarning("Erreur RSA", f"Erreur lors du déchiffrement RSA : {e}")
                return
        else:
            key = self.key_entry.get()
            if not key and algo != "Carré de Polybe":  # Ajout de la condition pour exclure le carré de Polybe
                messagebox.showwarning("Attention", "Veuillez entrer une clé")
                return
                
            if algo == "Vigenère":
                decrypted = dechiffrer_vigenere(text, key)
            elif algo == "DES":
                if len(key) != 16:
                    messagebox.showwarning("Clé DES", "La clé DES doit contenir exactement 16 caractères hexadécimaux.")
                    return
                try:
                    key_bytes = bytes.fromhex(key)
                except Exception:
                    messagebox.showwarning("Clé DES", "La clé DES doit être en hexadécimal.")
                    return
                try:
                    ciphertext = bytes.fromhex(text)
                    plaintext_bytes = des_decrypt(ciphertext, key_bytes)
                    decrypted = plaintext_bytes.decode('utf-8', errors='ignore')
                except Exception as e:
                    messagebox.showwarning("Erreur DES", f"Erreur lors du déchiffrement DES : {e}")
                    return
            elif algo == "AES":
                if len(key) != 16:
                    messagebox.showwarning("Clé AES", "La clé AES doit contenir exactement 16 caractères.")
                    return
                try:
                    cipher_bytes = hex_to_bytes(text)
                except Exception:
                    messagebox.showwarning("Format", "Le texte chiffré AES doit être en hexadécimal.")
                    return
                key_bytes = [ord(c) for c in key]
                decrypted_bytes = []
                for i in range(0, len(cipher_bytes), 16):
                    block = cipher_bytes[i:i+16]
                    decrypted_bytes += aes_decrypt(block, key_bytes)
                decrypted = bytes_to_text(decrypted_bytes)
            elif algo == "Carré de Polybe":
                if key:  # Si une clé est fournie, l'utiliser
                    decrypted = decrypt_polybe(text, key)
                else:  # Sinon, utiliser le carré standard
                    decrypted = decrypt_polybe(text)
            elif algo == "SHA-256":
                messagebox.showinfo("Non disponible", "Le hachage SHA-256 est irréversible.")
                return

            else:
                decrypted = text
                
        self.output_text.config(state="normal")
        self.output_text.delete("1.0", "end")
        self.output_text.insert("1.0", decrypted)
        self.output_text.config(state="disabled")

    def clear_text(self):
        self.input_text.delete("1.0", "end")
        self.output_text.config(state="normal")
        self.output_text.delete("1.0", "end")
        self.output_text.config(state="disabled")

    def create_background_animation(self):
        """Crée une animation de particules en arrière-plan"""
        width = self.canvas.winfo_width()
        height = self.canvas.winfo_height()
        
        # Créer des particules
        for _ in range(50):
            x = random.randint(0, width)
            y = random.randint(0, height)
            size = random.randint(2, 4)
            speed_x = random.uniform(-1, 1)
            speed_y = random.uniform(-1, 1)
            color = self.get_random_color()
            
            particle = self.canvas.create_oval(
                x-size, y-size, x+size, y+size,
                fill=color, outline=""
            )
            self.particles.append({
                "id": particle,
                "x": x,
                "y": y,
                "speed_x": speed_x,
                "speed_y": speed_y,
                "size": size
            })
        
        # Animer les particules
        self.animate_particles()
    
    def animate_particles(self):
        """Anime les particules en arrière-plan"""
        width = self.canvas.winfo_width()
        height = self.canvas.winfo_height()
        
        for particle in self.particles:
            # Mettre à jour la position
            particle["x"] += particle["speed_x"]
            particle["y"] += particle["speed_y"]
            
            # Rebondir sur les bords
            if particle["x"] <= 0 or particle["x"] >= width:
                particle["speed_x"] *= -1
            if particle["y"] <= 0 or particle["y"] >= height:
                particle["speed_y"] *= -1
            
            # Mettre à jour la position visuelle
            self.canvas.coords(
                particle["id"],
                particle["x"]-particle["size"],
                particle["y"]-particle["size"],
                particle["x"]+particle["size"],
                particle["y"]+particle["size"]
            )
        
        # Programmer la prochaine animation
        self.after(30, self.animate_particles)
    
    def get_random_color(self):
        """Génère une couleur aléatoire pour les particules"""
        r = random.randint(50, 150)
        g = random.randint(50, 150)
        b = random.randint(200, 255)
        return f"#{r:02x}{g:02x}{b:02x}"

class RoundedButton(tk.Canvas):
    def __init__(self, parent, text, command=None, style="Accent.TButton", width=180, height=50, **kwargs):
        super().__init__(parent, highlightthickness=0, width=width, height=height, bg="#121212", bd=0, relief="flat", **kwargs)
        self.command = command
        self.style = style
        self.btn_width = width
        self.btn_height = height
        
        # Get style properties
        style_obj = ttk.Style()
        if style == "Link.TButton":
            bg = "#121212"  # Couleur de fond pour les boutons de type lien
        else:
            bg = style_obj.lookup(style, "background") or "#4a6bff"
        fg = style_obj.lookup(style, "foreground") or "white"
        font_config = style_obj.lookup(style, "font")
        if font_config:
            self.button_font = font.Font(font=font_config)
        else:
            self.button_font = font.Font(family="Segoe UI", size=12, weight="bold")
        self.bg_normal = bg
        self.bg_hover = style_obj.lookup(style, "background", ("active",)) or "#3a56c5"
        self.fg = fg
        
        # Draw rounded rectangle
        self.rect = self.create_rounded_rect(5, 5, width-5, height-5, 25, fill=self.bg_normal, outline="")
        # Draw text centered
        self.text_id = self.create_text(width//2, height//2, text=text, fill=self.fg, font=self.button_font)
        
        # Bind events
        self.bind("<Button-1>", self._on_click)
        self.bind("<Enter>", self._on_enter)
        self.bind("<Leave>", self._on_leave)
        self.tag_bind(self.rect, "<Button-1>", self._on_click)
        self.tag_bind(self.text_id, "<Button-1>", self._on_click)
        self.tag_bind(self.rect, "<Enter>", self._on_enter)
        self.tag_bind(self.text_id, "<Enter>", self._on_enter)
        self.tag_bind(self.rect, "<Leave>", self._on_leave)
        self.tag_bind(self.text_id, "<Leave>", self._on_leave)
        
    def create_rounded_rect(self, x1, y1, x2, y2, radius, **kwargs):
        points = [
            x1+radius, y1,
            x2-radius, y1,
            x2, y1,
            x2, y1+radius,
            x2, y2-radius,
            x2, y2,
            x2-radius, y2,
            x1+radius, y2,
            x1, y2,
            x1, y2-radius,
            x1, y1+radius,
            x1, y1
        ]
        return self.create_polygon(points, smooth=True, **kwargs)
    
    def _on_click(self, event):
        if self.command:
            self.command()
    
    def _on_enter(self, event):
        self.itemconfig(self.rect, fill=self.bg_hover)
    
    def _on_leave(self, event):
        self.itemconfig(self.rect, fill=self.bg_normal)

# Point d'entrée de l'application
if __name__ == "__main__":
    # Vérifier si ttkbootstrap est installé
    try:
        import ttkbootstrap
    except ImportError:
        print("Installation de ttkbootstrap...")
        import subprocess
        subprocess.check_call([sys.executable, "-m", "pip", "install", "ttkbootstrap"])
        import ttkbootstrap
    # Vérifier si PIL est installé
    try:
        from PIL import Image, ImageTk, ImageDraw, ImageFilter
    except ImportError:
        print("Installation de Pillow...")
        import subprocess
        subprocess.check_call([sys.executable, "-m", "pip", "install", "Pillow"])
        from PIL import Image, ImageTk, ImageDraw, ImageFilter
    app = CryptoApp()
    app.mainloop()
